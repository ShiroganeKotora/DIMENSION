import Mathlib

/-!
# FewOrdersLower：(c) の下界の側（1 次元の数え上げ）

README の (vii)(c) の問い：d 個の頂点の並べ方の族 F で、ノルム Δ 以下・総和 0 のどの割り当てにも
途中までの和がすべて KΔ 以下になる並べ方が F の中にある、というもの。その族の大きさの下界。

ここで示すこと（1 次元、d = 2n、a_v = ±Δ を半々に置く割り当てだけを使う）：
* `card_le_card_mul_of_cover`：被覆の数え上げ（|A| ≤ |F|·M）。
* `N_bound`：[-K, K] に留まる ±1 の歩みの数の上界（転送行列の固有ベクトル sin による）。
  長さ n の歩みは (2cos h)^n / sin h 個以下、h = π/(2K+2)。
* `one_dim_family_lower`：C(2n, n)·sin h ≤ |F|·(2cos h)^(2n)。
* `one_dim_family_lower'`：sin h ≤ (2n+1)·|F|·(cos h)^(2n)、すなわち
  |F| ≥ sin h /(d+1) · (1/cos h)^d。
* `half_lt_cos`：K ≥ 1 なら cos h > 1/2。よってこの下界の底 1/cos h は 2 未満で、2^d は否定されない。

既知との照合：区間に留まる単純ランダムウォークの数を経路グラフの最大固有値 2cos(π/(m+1))
で抑えるのは標準的な事実（転送行列法）。ここでは自分の言葉で固有ベクトルの優解として証明した。
原典にない限定：K は自然数（実数の K は ⌊K⌋ に置き換えれば同じ結論）、d は偶数。
-/

namespace DIMENTION.FewOrdersLower

open Finset Real

/-- 被覆の数え上げ：A のどの元も F のどれかで「よい」とされ、F の各元がよいとする A の元が
M 個以下なら、|A| ≤ |F|·M。 -/
theorem card_le_card_mul_of_cover {α β : Type*} [DecidableEq α] (A : Finset α) (F : Finset β)
    (good : β → α → Prop) [∀ b, DecidablePred (good b)] (M : ℕ)
    (hM : ∀ b ∈ F, (A.filter (good b)).card ≤ M)
    (hcov : ∀ a ∈ A, ∃ b ∈ F, good b a) : A.card ≤ F.card * M := by
  calc A.card ≤ (F.biUnion fun b => A.filter (good b)).card := by
        apply card_le_card
        intro a ha
        obtain ⟨b, hb, hg⟩ := hcov a ha
        exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨ha, hg⟩⟩
    _ ≤ ∑ b ∈ F, (A.filter (good b)).card := card_biUnion_le
    _ ≤ ∑ _b ∈ F, M := sum_le_sum hM
    _ = F.card * M := by rw [sum_const, smul_eq_mul]

/-- 出発点 x から、途中までの和がすべて [-K, K] に入る。 -/
def OKfrom (K x : ℤ) (l : List ℤ) : Prop := ∀ t : ℕ, |x + (l.take t).sum| ≤ K

lemma okfrom_cons (K x b : ℤ) (l : List ℤ) :
    OKfrom K x (b :: l) ↔ |x| ≤ K ∧ OKfrom K (x + b) l := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun t => ?_⟩
    simpa [List.take_succ_cons, List.sum_cons, add_assoc] using h (t + 1)
  · rintro ⟨h0, h⟩ t
    cases t with
    | zero => simpa using h0
    | succ t => simpa [List.take_succ_cons, List.sum_cons, add_assoc] using h t

/-- 長さ n の ±1 の列の全体。 -/
def signs : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n + 1 => (signs n).image (List.cons 1) ∪ (signs n).image (List.cons (-1))

lemma mem_signs {n : ℕ} {l : List ℤ} :
    l ∈ signs n ↔ l.length = n ∧ ∀ b ∈ l, b = 1 ∨ b = -1 := by
  induction n generalizing l with
  | zero => cases l <;> simp [signs]
  | succ n ih =>
    cases l with
    | nil => simp [signs]
    | cons b l =>
      simp only [signs, mem_union, mem_image, List.cons.injEq, ih, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro (⟨a, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨a, ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨by omega, Or.inl rfl, h2⟩
        · exact ⟨by omega, Or.inr rfl, h2⟩
      · rintro ⟨hl, hb | hb, h2⟩
        · exact Or.inl ⟨l, ⟨by omega, h2⟩, hb.symm, rfl⟩
        · exact Or.inr ⟨l, ⟨by omega, h2⟩, hb.symm, rfl⟩

open Classical in
/-- 長さ n で、x から出て [-K, K] に留まる ±1 の歩みの数。 -/
noncomputable def N (K : ℤ) (n : ℕ) (x : ℤ) : ℕ := ((signs n).filter (OKfrom K x)).card

lemma N_out (K : ℤ) (n : ℕ) (x : ℤ) (hx : ¬ |x| ≤ K) : N K n x = 0 := by
  classical
  unfold N
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l _ h
  exact hx (by simpa using h 0)

lemma N_zero_le (K x : ℤ) : N K 0 x ≤ 1 := by
  classical
  unfold N
  calc _ ≤ (signs 0).card := card_filter_le _ _
    _ = 1 := by simp [signs]

lemma N_succ_le (K : ℤ) (n : ℕ) (x : ℤ) (hx : |x| ≤ K) :
    N K (n + 1) x ≤ N K n (x + 1) + N K n (x - 1) := by
  classical
  unfold N
  simp only [signs, filter_union, filter_image]
  refine (card_union_le _ _).trans (add_le_add ((card_image_le).trans ?_) ((card_image_le).trans ?_))
  · apply le_of_eq; congr 1; apply filter_congr; intro l _
    simp [okfrom_cons, hx]
  · apply le_of_eq; congr 1; apply filter_congr; intro l _
    simp [okfrom_cons, hx, sub_eq_add_neg]

/-- 転送行列の優解による上界：|x| ≤ K+1 で
N(n, x)·sin h ≤ (2cos h)^n · sin(h(x+K+1))、h = π/(2K+2)。 -/
theorem N_bound (K n : ℕ) (x : ℤ) (hx : |x| ≤ (K : ℤ) + 1) :
    (N K n x : ℝ) * sin (π / (2 * K + 2)) ≤
      (2 * cos (π / (2 * K + 2))) ^ n * sin (π / (2 * K + 2) * (x + K + 1)) := by
  set h := π / (2 * (K : ℝ) + 2) with hh
  have hpos : (0 : ℝ) < 2 * K + 2 := by positivity
  have h0 : 0 < h := div_pos pi_pos hpos
  have hmul : h * (2 * K + 2) = π := by rw [hh]; field_simp
  have hcos : 0 ≤ cos h := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [pi_pos]
  -- sin の値は [0, π] で非負、[h, π-h] で sin h 以上
  have fnn : ∀ y : ℤ, |y| ≤ (K : ℤ) + 1 → 0 ≤ sin (h * (y + K + 1)) := by
    intro y hy
    rw [abs_le] at hy
    have h1 : (-(K : ℝ) - 1) ≤ y := by
      have := (Int.cast_le (R := ℝ)).mpr hy.1; push_cast at this; linarith
    have h2 : (y : ℝ) ≤ K + 1 := by exact_mod_cast hy.2
    apply sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
  have fge : ∀ y : ℤ, |y| ≤ (K : ℤ) → sin h ≤ sin (h * (y + K + 1)) := by
    intro y hy
    rw [abs_le] at hy
    have h1 : (-(K : ℝ)) ≤ y := by exact_mod_cast hy.1
    have h2 : (y : ℝ) ≤ K := by exact_mod_cast hy.2
    set a := h * (y + K + 1)
    have ha1 : h ≤ a := by simp only [a]; nlinarith
    have ha2 : a ≤ π - h := by simp only [a]; nlinarith
    by_cases hc : a ≤ π / 2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hc ha1
    · rw [← sin_pi_sub a]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hrec : ∀ y : ℤ, sin (h * (((y + 1 : ℤ) : ℝ) + K + 1)) + sin (h * (((y - 1 : ℤ) : ℝ) + K + 1))
      = 2 * cos h * sin (h * (y + K + 1)) := by
    intro y
    have e1 : h * (((y + 1 : ℤ) : ℝ) + K + 1) = h * (y + K + 1) + h := by push_cast; ring
    have e2 : h * (((y - 1 : ℤ) : ℝ) + K + 1) = h * (y + K + 1) - h := by push_cast; ring
    rw [e1, e2, sin_add, sin_sub]; ring
  induction n generalizing x with
  | zero =>
    by_cases hk : |x| ≤ (K : ℤ)
    · have := N_zero_le K x
      have hN : (N K 0 x : ℝ) ≤ 1 := by exact_mod_cast this
      have := fge x hk
      have := sin_pos_of_pos_of_lt_pi h0 (by
        have : (2 : ℝ) ≤ 2 * K + 2 := by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
        rw [hh, div_lt_iff₀ hpos]; nlinarith [pi_pos])
      simp only [pow_zero, one_mul]
      nlinarith
    · rw [N_out _ _ _ hk]; simpa using fnn x hx
  | succ n ih =>
    by_cases hk : |x| ≤ (K : ℤ)
    · have hle := N_succ_le K n x hk
      have hle' : (N K (n + 1) x : ℝ) ≤ N K n (x + 1) + N K n (x - 1) := by exact_mod_cast hle
      have hx1 : |x + 1| ≤ (K : ℤ) + 1 := by rw [abs_le] at hk ⊢; omega
      have hx2 : |x - 1| ≤ (K : ℤ) + 1 := by rw [abs_le] at hk ⊢; omega
      have i1 := ih (x + 1) hx1
      have i2 := ih (x - 1) hx2
      have hs' : 0 ≤ sin h := by
        apply sin_nonneg_of_nonneg_of_le_pi h0.le
        rw [hh, div_le_iff₀ hpos]; nlinarith [pi_pos, (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      calc (N K (n + 1) x : ℝ) * sin h ≤ (N K n (x + 1) + N K n (x - 1)) * sin h :=
            mul_le_mul_of_nonneg_right hle' hs'
        _ = N K n (x + 1) * sin h + N K n (x - 1) * sin h := by ring
        _ ≤ (2 * cos h) ^ n * sin (h * (((x + 1 : ℤ) : ℝ) + K + 1)) +
              (2 * cos h) ^ n * sin (h * (((x - 1 : ℤ) : ℝ) + K + 1)) := add_le_add i1 i2
        _ = (2 * cos h) ^ (n + 1) * sin (h * (x + K + 1)) := by
            rw [← mul_add, hrec, pow_succ]; ring
    · rw [N_out _ _ _ hk]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (pow_nonneg (by linarith) _) (fnn x hx)

/-- ±Δ を半々に置く割り当て（T の頂点に +Δ、残りに −Δ）。 -/
def signAssign {d : ℕ} (Δ : ℝ) (T : Finset (Fin d)) (v : Fin d) : ℝ := if v ∈ T then Δ else -Δ

lemma signAssign_list {d : ℕ} (Δ : ℝ) (T : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) :
    (List.ofFn fun i => signAssign Δ T (σ i)) =
      (List.ofFn fun i => (if σ i ∈ T then (1 : ℤ) else -1)).map (fun z : ℤ => (z : ℝ) * Δ) := by
  rw [List.map_ofFn]; congr 1; funext i
  simp only [Function.comp, signAssign]; split_ifs <;> simp

/-- 主定理（1 次元の下界）：族 F が ±Δ 半々の割り当てまで含めてすべてを覆うなら
C(2n, n)·sin h ≤ |F|·(2cos h)^(2n)、h = π/(2K+2)。 -/
theorem one_dim_family_lower (n K : ℕ) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (2 * n))))
    (hcov : ∀ a : Fin (2 * n) → ℝ, (∀ v, |a v| ≤ Δ) → ∑ v, a v = 0 →
      ∃ σ ∈ F, ∀ t : ℕ, |((List.ofFn fun i => a (σ i)).take t).sum| ≤ K * Δ) :
    ((2 * n).choose n : ℝ) * sin (π / (2 * K + 2)) ≤
      F.card * (2 * cos (π / (2 * K + 2))) ^ (2 * n) := by
  classical
  set A := (univ : Finset (Fin (2 * n))).powersetCard n
  let good : Equiv.Perm (Fin (2 * n)) → Finset (Fin (2 * n)) → Prop := fun σ T =>
    ∀ t : ℕ, |((List.ofFn fun i => signAssign Δ T (σ i)).take t).sum| ≤ K * Δ
  -- 各並べ方がよいとする割り当ては N(2n, 0) 個以下
  have hM : ∀ σ ∈ F, (A.filter (good σ)).card ≤ N K (2 * n) 0 := by
    intro σ _
    unfold N
    refine card_le_card_of_injOn (fun T => List.ofFn fun i => (if σ i ∈ T then (1 : ℤ) else -1))
      ?_ ?_
    · intro T hT
      rw [coe_filter] at hT
      obtain ⟨_, hg⟩ := hT
      rw [coe_filter]
      refine ⟨mem_signs.2 ⟨by simp, ?_⟩, ?_⟩
      · intro b hb
        rw [List.mem_ofFn] at hb
        obtain ⟨i, rfl⟩ := hb
        split_ifs <;> simp
      · intro t
        have := hg t
        rw [signAssign_list, ← List.map_take, List.sum_map_mul_right, abs_mul,
          abs_of_pos hΔ] at this
        have h2 : |(((List.ofFn fun i => (if σ i ∈ T then (1 : ℤ) else -1)).take t).map
            (fun z : ℤ => (z : ℝ))).sum| ≤ K := le_of_mul_le_mul_right this hΔ
        rw [← Int.cast_list_sum, ← Int.cast_abs] at h2
        simpa using (show |(((List.ofFn fun i => (if σ i ∈ T then (1 : ℤ) else -1)).take t)).sum|
          ≤ (K : ℤ) by exact_mod_cast h2)
    · intro T _ T' _ heq
      have hf := List.ofFn_injective heq
      ext v
      have := congrFun hf (σ.symm v)
      simp only [Equiv.apply_symm_apply] at this
      by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ T' <;> simp_all
  -- 被覆
  have hcov' : ∀ T ∈ A, ∃ σ ∈ F, good σ T := by
    intro T hT
    have hTc : T.card = n := (mem_powersetCard.1 hT).2
    apply hcov
    · intro v; unfold signAssign; split_ifs <;> simp [abs_of_pos hΔ]
    · unfold signAssign
      rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, hTc]
      have : (filter (fun x => x ∉ T) univ).card = n := by
        rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, hTc]; omega
      rw [this]; simp
  have hcard := card_le_card_mul_of_cover A F good _ hM hcov'
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hcard
  have hcardR : ((2 * n).choose n : ℝ) ≤ F.card * N K (2 * n) 0 := by exact_mod_cast hcard
  have hb := N_bound K (2 * n) 0 (by simp; positivity)
  have hpos : (0 : ℝ) < 2 * K + 2 := by positivity
  have hs : 0 ≤ sin (π / (2 * K + 2)) := by
    apply sin_nonneg_of_nonneg_of_le_pi (div_pos pi_pos hpos).le
    rw [div_le_iff₀ hpos]; nlinarith [pi_pos, (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hone : sin (π / (2 * K + 2) * (((0 : ℤ) : ℝ) + K + 1)) ≤ 1 := sin_le_one _
  have hcos : 0 ≤ cos (π / (2 * K + 2)) := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π / (2 * K + 2) := (div_pos pi_pos hpos).le
      linarith [pi_pos]
    · rw [div_le_iff₀ hpos]; nlinarith [pi_pos, (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hlam : 0 ≤ (2 * cos (π / (2 * K + 2))) ^ (2 * n) := pow_nonneg (by linarith) _
  have hF : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  calc ((2 * n).choose n : ℝ) * sin (π / (2 * K + 2))
      ≤ F.card * N K (2 * n) 0 * sin (π / (2 * K + 2)) := mul_le_mul_of_nonneg_right hcardR hs
    _ = F.card * ((N K (2 * n) 0 : ℝ) * sin (π / (2 * K + 2))) := by ring
    _ ≤ F.card * ((2 * cos (π / (2 * K + 2))) ^ (2 * n) *
          sin (π / (2 * K + 2) * (((0 : ℤ) : ℝ) + K + 1))) := mul_le_mul_of_nonneg_left hb hF
    _ ≤ F.card * ((2 * cos (π / (2 * K + 2))) ^ (2 * n) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hF
        exact mul_le_mul_of_nonneg_left hone hlam
    _ = F.card * (2 * cos (π / (2 * K + 2))) ^ (2 * n) := by ring

/-- 系：sin h ≤ (2n+1)·|F|·(cos h)^(2n)。すなわち |F| ≥ sin h /(d+1) · (1/cos h)^d（d = 2n）。 -/
theorem one_dim_family_lower' (n K : ℕ) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (2 * n))))
    (hcov : ∀ a : Fin (2 * n) → ℝ, (∀ v, |a v| ≤ Δ) → ∑ v, a v = 0 →
      ∃ σ ∈ F, ∀ t : ℕ, |((List.ofFn fun i => a (σ i)).take t).sum| ≤ K * Δ) :
    sin (π / (2 * K + 2)) ≤ (2 * n + 1) * F.card * cos (π / (2 * K + 2)) ^ (2 * n) := by
  have h := one_dim_family_lower n K Δ hΔ F hcov
  have hc : (4 : ℝ) ^ n ≤ (2 * n + 1) * ((2 * n).choose n) := by
    have := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 * K + 2 := by positivity
  have hs : 0 ≤ sin (π / (2 * K + 2)) := by
    apply sin_nonneg_of_nonneg_of_le_pi (div_pos pi_pos hpos).le
    rw [div_le_iff₀ hpos]; nlinarith [pi_pos, (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have e : (2 * cos (π / (2 * K + 2))) ^ (2 * n) = 4 ^ n * cos (π / (2 * K + 2)) ^ (2 * n) := by
    rw [mul_pow, pow_mul]; norm_num
  rw [e] at h
  have : 4 ^ n * sin (π / (2 * K + 2)) ≤
      4 ^ n * ((2 * n + 1) * F.card * cos (π / (2 * K + 2)) ^ (2 * n)) := by
    calc 4 ^ n * sin (π / (2 * K + 2)) ≤ (2 * n + 1) * ((2 * n).choose n) * sin (π / (2 * K + 2)) :=
          mul_le_mul_of_nonneg_right hc hs
      _ = (2 * n + 1) * (((2 * n).choose n) * sin (π / (2 * K + 2))) := by ring
      _ ≤ (2 * n + 1) * (F.card * (4 ^ n * cos (π / (2 * K + 2)) ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 ^ n * ((2 * n + 1) * F.card * cos (π / (2 * K + 2)) ^ (2 * n)) := by ring
  exact le_of_mul_le_mul_left this h4

/-- K ≥ 1 なら cos(π/(2K+2)) > 1/2。下界の底 1/cos h は 2 未満。 -/
theorem half_lt_cos (K : ℕ) (hK : 1 ≤ K) : 1 / 2 < cos (π / (2 * K + 2)) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpos : (0 : ℝ) < 2 * K + 2 := by positivity
  rw [← cos_pi_div_three]
  apply cos_lt_cos_of_nonneg_of_le_pi_div_two (div_pos pi_pos hpos).le (by linarith [pi_pos])
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith [pi_pos]

end DIMENTION.FewOrdersLower
