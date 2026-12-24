import Mathlib

/-!
# 少ない並べ方の族（README (ix) の (c)）・1 次元の核心の補題の組合せ部分

正の要素の並び（途中和 A_0 = 0 ≤ A_1 ≤ … ≤ A_m、一歩の増分は 1 以下）と、負の要素の絶対値の
並び（途中和 B_0 = 0 ≤ … ≤ B_n、同じ条件）を固定する。両者を混ぜる並べ方（符号の語）は
(0,0) から (m,n) への単調な格子路と一対一で、路が (i,j) を通るときの途中和は A_i − B_j である。

* `pathCount g m n i j`：(i,j) から (m,n) への単調な格子路で、通る点がすべて g を満たすものの数。
* `pathCount_ge_of_rect`：長方形 [i,i']×[j,j'] の点がすべて g を満たせば、
  `pathCount i' j' ≤ pathCount i j`。
* `two_pow_floor_le_pathCount`（主定理）：2 ≤ K、|A_m − B_n| + 1 ≤ K なら、途中和がすべて K 以下の
  符号の語は 2^⌊min(A_m, B_n)⌋ 個以上ある。**正負それぞれの中の並びがどうであっても**成り立つ。

証明の筋：A, B が整数 c を初めて越える添字を角にとると、隣り合う角の間の長方形では A, B ∈ [c, c+2)
なので |A − B| < 2。各長方形は両方向に 1 歩以上あるので、角から角へ行く路は 2 通り以上の分かれ方を持つ。

ここに無いもの（私の計算、Lean にしていない）：
* 一様な並べ方 = 一様な符号の語 × 正負それぞれの一様な並び（独立）。したがって総和 0・|a_v| ≤ 1 で
  確率 ≥ 2^⌊T⌋ / C(d, m)（T = 正の質量、m = 正の要素の数）。
* 大きさの段ごとの組分けと独立性による一般の a への拡張（K = (2+δ)/(1−δ)、δ = 1/2 で K = 5、
  θ ≈ 0.572）。最終報告に記載。

既知との照合：格子路の数え上げ（帯の中の単調路）は標準的な道具で、角の取り方による 2 倍の下界は
自分で組んだもの。FewOrders.lean の定義は使わない（写しもない）。
-/

namespace DIMENTION.FewOrders1D

open Classical in
/-- (i,j) から (m,n) への単調な格子路（i か j を 1 ずつ増やす）で、通る点がすべて g を満たすものの数。 -/
noncomputable def pathCount (g : ℕ → ℕ → Prop) (m n : ℕ) (i j : ℕ) : ℕ :=
  if g i j then
    (if i < m then pathCount g m n (i + 1) j else 0) +
    (if j < n then pathCount g m n i (j + 1) else 0) +
    (if m ≤ i ∧ n ≤ j then 1 else 0)
  else 0
termination_by (m - i) + (n - j)

section general

variable (g : ℕ → ℕ → Prop) (m n : ℕ)

theorem pathCount_eq (i j : ℕ) (h : g i j) :
    pathCount g m n i j =
      (if i < m then pathCount g m n (i + 1) j else 0) +
      (if j < n then pathCount g m n i (j + 1) else 0) +
      (if m ≤ i ∧ n ≤ j then 1 else 0) := by
  rw [pathCount]; simp [h]

theorem pathCount_end (h : g m n) : pathCount g m n m n = 1 := by
  rw [pathCount_eq g m n m n h]; simp

theorem pathCount_step_i {i j : ℕ} (h : g i j) (hi : i < m) :
    pathCount g m n (i + 1) j ≤ pathCount g m n i j := by
  rw [pathCount_eq g m n i j h, if_pos hi]; omega

theorem pathCount_step_j {i j : ℕ} (h : g i j) (hj : j < n) :
    pathCount g m n i (j + 1) ≤ pathCount g m n i j := by
  rw [pathCount_eq g m n i j h, if_pos hj]; omega

theorem pathCount_step_both {i j : ℕ} (h : g i j) (hi : i < m) (hj : j < n) :
    pathCount g m n (i + 1) j + pathCount g m n i (j + 1) ≤ pathCount g m n i j := by
  rw [pathCount_eq g m n i j h, if_pos hi, if_pos hj]; omega

/-- 長方形 [i, i+a]×[j, j+b]（(m,n) の内側）の点がすべて g を満たせば、
(i+a, j+b) からの路の数は (i,j) からの路の数以下。 -/
theorem pathCount_ge_of_rect :
    ∀ (s a b i j : ℕ), a + b = s → i + a ≤ m → j + b ≤ n →
      (∀ i' j', i ≤ i' → i' ≤ i + a → j ≤ j' → j' ≤ j + b → g i' j') →
      pathCount g m n (i + a) (j + b) ≤ pathCount g m n i j := by
  intro s
  induction s with
  | zero =>
    intro a b i j hs _ _ _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  | succ s ih =>
    intro a b i j hs hia hjb hg
    have hgij : g i j := hg i j le_rfl (by omega) le_rfl (by omega)
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have h1 := ih 0 b' i (j + 1) (by omega) (by omega) (by omega)
        (fun i' j' h1 h2 h3 h4 => hg i' j' h1 h2 (by omega) (by omega))
      have h2 := pathCount_step_j g m n hgij (j := j) (by omega)
      simp only [Nat.add_zero] at h1 ⊢
      rw [show j + (b' + 1) = j + 1 + b' by omega]
      exact h1.trans h2
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h1 := ih a' b (i + 1) j (by omega) (by omega) (by omega)
        (fun i' j' h1 h2 h3 h4 => hg i' j' (by omega) (by omega) h3 h4)
      have h2 := pathCount_step_i g m n hgij (i := i) (by omega)
      rw [show i + (a' + 1) = i + 1 + a' by omega]
      exact h1.trans h2

/-- 長方形の版（端点で書いたもの）。 -/
theorem pathCount_ge_of_rect' {i j i' j' : ℕ} (hii : i ≤ i') (hjj : j ≤ j') (him : i' ≤ m)
    (hjn : j' ≤ n) (hg : ∀ x y, i ≤ x → x ≤ i' → j ≤ y → y ≤ j' → g x y) :
    pathCount g m n i' j' ≤ pathCount g m n i j := by
  have := pathCount_ge_of_rect g m n ((i' - i) + (j' - j)) (i' - i) (j' - j) i j rfl
    (by omega) (by omega) (fun x y h1 h2 h3 h4 => hg x y h1 (by omega) h3 (by omega))
  rwa [show i + (i' - i) = i' by omega, show j + (j' - j) = j' by omega] at this

end general

section reals

variable (A B : ℕ → ℝ) (m n : ℕ)

/-- 一歩の増分が [0,1] の途中和の条件。 -/
def UnitSteps (A : ℕ → ℝ) (m : ℕ) : Prop := ∀ i < m, A i ≤ A (i + 1) ∧ A (i + 1) ≤ A i + 1

theorem UnitSteps.mono {A : ℕ → ℝ} {m : ℕ} (hA : UnitSteps A m) :
    ∀ {i k : ℕ}, i ≤ k → k ≤ m → A i ≤ A k := by
  intro i k hik hkm
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hA k (by omega)).1

/-- 初めて c を越える添字：i ≤ m、A_i < c ≤ A_m なら、A_{i'} ∈ [c, c+1) となる i' ∈ (i, m] があり、
その手前はすべて c 未満（増分 1 以下を使う）。 -/
theorem exists_first_cross {A : ℕ → ℝ} {m : ℕ} (hA : UnitSteps A m) {i : ℕ} {c : ℝ}
    (him : i ≤ m) (hi : A i < c) (hcm : c ≤ A m) :
    ∃ i', i < i' ∧ i' ≤ m ∧ c ≤ A i' ∧ A i' < c + 1 ∧ ∀ k, i ≤ k → k < i' → A k < c := by
  have hex : ∃ k, c ≤ A k ∧ k ≤ m := ⟨m, hcm, le_rfl⟩
  classical
  let i' := Nat.find hex
  have hspec : c ≤ A i' ∧ i' ≤ m := Nat.find_spec hex
  have hmin : ∀ k < i', k ≤ m → A k < c := fun k hk hkm =>
    lt_of_not_ge fun h => Nat.find_min hex hk ⟨h, hkm⟩
  have hii : i < i' := by
    by_contra hle
    push Not at hle
    have hmono := hA.mono hle (by omega)
    linarith [hspec.1]
  refine ⟨i', hii, hspec.2, hspec.1, ?_, ?_⟩
  · have hpos : 0 < i' := by omega
    have hprev : A (i' - 1) < c := hmin (i' - 1) (by omega) (by omega)
    have hstep := (hA (i' - 1) (by omega)).2
    rw [show i' - 1 + 1 = i' by omega] at hstep
    linarith
  · intro k _ hk
    exact hmin k hk (by omega)

/-- 主定理：2 ≤ K、|A_m − B_n| + 1 ≤ K なら、途中和の絶対値がすべて K 以下の単調格子路は
2^⌊min(A_m, B_n)⌋ 本以上。 -/
theorem two_pow_floor_le_pathCount (K : ℝ) (hA : UnitSteps A m) (hB : UnitSteps B n)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hK2 : 2 ≤ K) (hK : |A m - B n| + 1 ≤ K) :
    2 ^ ⌊min (A m) (B n)⌋₊ ≤ pathCount (fun i j => |A i - B j| ≤ K) m n 0 0 := by
  set g : ℕ → ℕ → Prop := fun i j => |A i - B j| ≤ K with hgdef
  set M := min (A m) (B n) with hMdef
  have hM0 : 0 ≤ M := by
    have h1 := hA.mono (Nat.zero_le m) le_rfl
    have h2 := hB.mono (Nat.zero_le n) le_rfl
    rw [hA0] at h1; rw [hB0] at h2
    exact le_min h1 h2
  -- 帰納法の主張：c ≤ A_i, B_j < c+1 なら 2^(⌊M⌋ − c) ≤ pathCount i j
  have key : ∀ t : ℕ, ∀ c : ℕ, ∀ i j : ℕ, ⌊M⌋₊ - c = t → i ≤ m → j ≤ n →
      (c : ℝ) ≤ A i → A i < c + 1 → (c : ℝ) ≤ B j → B j < c + 1 →
      2 ^ (⌊M⌋₊ - c) ≤ pathCount g m n i j := by
    intro t
    induction t with
    | zero =>
      intro c i j ht him hjn hAi _ hBj _
      rw [ht, pow_zero]
      -- 長方形 [i,m]×[j,n] は全部良い
      have hc : M < (c : ℝ) + 1 := by
        have := Nat.lt_floor_add_one M
        have hle : (⌊M⌋₊ : ℝ) ≤ c := by exact_mod_cast (show ⌊M⌋₊ ≤ c by omega)
        linarith
      have hg : ∀ x y, i ≤ x → x ≤ m → j ≤ y → y ≤ n → g x y := by
        intro x y h1 h2 h3 h4
        have hx1 := hA.mono h1 h2
        have hx2 := hA.mono h2 le_rfl
        have hy1 := hB.mono h3 h4
        have hy2 := hB.mono h4 le_rfl
        have habs := le_abs_self (A m - B n)
        have habs' := neg_abs_le (A m - B n)
        have hMa : M ≤ A m := min_le_left _ _
        have hMb : M ≤ B n := min_le_right _ _
        have hMcase : M = A m ∨ M = B n := by
          rcases le_total (A m) (B n) with h | h
          · left; exact min_eq_left h
          · right; exact min_eq_right h
        show |A x - B y| ≤ K
        rw [abs_le]
        constructor
        · rcases hMcase with h | h <;> nlinarith
        · rcases hMcase with h | h <;> nlinarith
      have hend : pathCount g m n m n = 1 :=
        pathCount_end g m n (hg m n him le_rfl hjn le_rfl)
      have := pathCount_ge_of_rect' g m n him hjn le_rfl le_rfl hg
      omega
    | succ t ih =>
      intro c i j ht him hjn hAi hAi' hBj hBj'
      have hcM : ((c : ℝ) + 1) ≤ M := by
        have h1 : c + 1 ≤ ⌊M⌋₊ := by omega
        have h2 : ((c + 1 : ℕ) : ℝ) ≤ M := (Nat.le_floor_iff hM0).1 h1
        exact_mod_cast h2
      obtain ⟨i', hii', hi'm, hAi'1, hAi'2, _⟩ :=
        exists_first_cross hA (c := (c : ℝ) + 1) him hAi' (hcM.trans (min_le_left _ _))
      obtain ⟨j', hjj', hj'n, hBj'1, hBj'2, _⟩ :=
        exists_first_cross hB (c := (c : ℝ) + 1) hjn hBj' (hcM.trans (min_le_right _ _))
      have hih := ih (c + 1) i' j' (by omega) hi'm hj'n (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      have hg : ∀ x y, i ≤ x → x ≤ i' → j ≤ y → y ≤ j' → g x y := by
        intro x y h1 h2 h3 h4
        have hx1 := hA.mono h1 (h2.trans hi'm)
        have hx2 := hA.mono h2 hi'm
        have hy1 := hB.mono h3 (h4.trans hj'n)
        have hy2 := hB.mono h4 hj'n
        show |A x - B y| ≤ K
        rw [abs_le]; constructor <;> linarith
      have hgij : g i j := hg i j le_rfl hii'.le le_rfl hjj'.le
      have hboth := pathCount_step_both g m n hgij (by omega) (by omega)
      have hr1 := pathCount_ge_of_rect' g m n (i := i + 1) (j := j) (by omega) hjj'.le hi'm hj'n
        (fun x y h1 h2 h3 h4 => hg x y (by omega) h2 h3 h4)
      have hr2 := pathCount_ge_of_rect' g m n (i := i) (j := j + 1) hii'.le (by omega) hi'm hj'n
        (fun x y h1 h2 h3 h4 => hg x y h1 h2 (by omega) h4)
      have hpow : 2 ^ (⌊M⌋₊ - c) = 2 * 2 ^ (⌊M⌋₊ - (c + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      omega
  have h0 := key (⌊M⌋₊ - 0) 0 0 0 rfl (Nat.zero_le _) (Nat.zero_le _)
    (by rw [hA0]; simp) (by rw [hA0]; norm_num) (by rw [hB0]; simp) (by rw [hB0]; norm_num)
  simpa using h0

end reals

/-- 二項係数の重みつきの上界 C(r,m)·x^m ≤ (1+x)^r。x = 2^{−δ} とすると、片側の要素がすべて δ 以上の
組で「良い語 ≥ 2^{δm − 定数}」から割合 ≥ 定数·(1+2^{−δ})^{−r} が出る（その段は私の計算）。 -/
theorem choose_mul_pow_le (x : ℝ) (hx : 0 ≤ x) {r m : ℕ} (hm : m ≤ r) :
    (r.choose m : ℝ) * x ^ m ≤ (1 + x) ^ r := by
  rw [add_comm, add_pow]
  have := Finset.single_le_sum (f := fun k => x ^ k * 1 ^ (r - k) * (r.choose k : ℝ))
    (fun k _ => by positivity) (Finset.mem_range.2 (by omega : m < r + 1))
  simpa [mul_comm] using this

end DIMENTION.FewOrders1D
