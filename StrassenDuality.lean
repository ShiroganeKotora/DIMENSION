import Mathlib

/-!
# Strassen の漸近スペクトルの双対定理（抽象版）

順序つき可換半環 `R` 上の Strassen 前順序 `P` について：

1. `StrassenPreorder`：Strassen 前順序（構造）と実体（`ℕ`、`ℝ≥0` の通常の順序）。
2. `AsympLe`：漸近前順序 `a ≲ b`。前順序・和と積で単調・それ自身が Strassen 前順序（`asymp`）。
3. `spectralPoints`：単調な半環準同型 `R →+* ℝ` の集合 `X`。易しい向き `le_of_asympLe`。
4. 難しい向きの部品：
   (a) Zorn の補題による極大延長の存在 `exists_maximal_extension`、
   (b)(c) 全順序の Strassen 前順序から `φ(a) = inf {r/s : s·a ≤ r}` が
       単調な半環準同型になること `rateHom`, `rateHom_mem`。
5. `X` の各点収束位相でのコンパクト性 `isCompact_specSet`。

出典：Strassen (1988)、Zuiddam の学位論文第 2 章の標準的な定式化を自分の言葉で再構成した。
原典との差：(iii) は Zuiddam 型「`b ≠ 0` なら `a ≤ r·b` となる `r : ℕ` がある」で置いた
（依頼の「`1 ≤ a ≤ r`」型からは `ofUnitBounds` で作れる。`ℝ≥0` は依頼の型を満たさないため）。
漸近前順序の「`x_N = 2^{o(N)}`」は `Subexp`（どの `ε > 0` にも `C` があって `x_N ≤ C(1+ε)^N`）で置いた。
-/

namespace DIMENTION.StrassenDuality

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

end DIMENTION.StrassenDuality
