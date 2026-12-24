import Mathlib

/-!
# テンソルの類の半環と Strassen 双対定理（抽象版と土台の接続）

二つの形式化をつなぐ：

* 写し `Duality`（元：StrassenDuality.lean、定義・証明とも変更なし）：Strassen 前順序・漸近前順序・
  双対定理 `StrassenPreorder.asympLe_iff`。
* 写し `Base`（元：TensorCompact.lean の前半、および TensorExtend.lean の一部）：テンソル・制限・
  クロネッカー積・直和・スペクトル点・切断ランクの点。

新規部分（`section TensorSemiring`）の主な結果:
* `TClass K J`：`Σ n, Tensor K n` を「互いに制限」で割った商。`instCommSemiring`：和は直和 `dsum`、
  積は `tprod`、0 は零テンソル（形 0）、1 は `unitT`。
* `strassen K J : StrassenPreorder (TClass K J)`：制限から誘導した前順序。
  `natCast_eq_diag`：自然数 `q` の像は `diag K univ q`。`diag_univ_restricts_iff`：
  `diag univ m ≤ diag univ n ↔ m ≤ n`。アルキメデス性は「零でなければ単位以上・成分の個数以下」から。
* `spectralEquiv : (strassen K J).spectralPoints ≃ SpectralPoint K J`（値は `φ (mk T) = P.F T`）。
* `asymp_restricts_iff`：`AsympRestricts T S ↔ ∀ P : SpectralPoint K J, P.F T ≤ P.F S`。

原典にない限定（備考）:
* 半環と前順序の部分は `[Nontrivial J]`（当事者が 2 人以上）を仮定する。当事者が 1 人だと
  `diag univ 5 ≤ diag univ 1`（行列のランクで 1 へ落とせる）となり、自然数の順序が反映されない。
  直和の可換性・零の扱いには `J` が空でないこと（`Nontrivial` から従う）を使う。
* 漸近制限 `AsympRestricts` の「`2^{o(N)}`」は写しの `Subexp`（どの `ε > 0` にも `C` があって
  `x N ≤ C(1+ε)^N`）で置き、対角テンソルは全当事者が共有する `diag K univ (x N)`、冪は写しの
  `tpow`（形は `pshape`）を使う。
* 写しの備考（元：TensorExtend.lean）：`dsum` が原典の直和と同じ意味になるのは `J` が空でないとき。
-/

namespace DIMENTION.TensorStrassen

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

/-! ## 写し（元：TensorCompact.lean、33〜732 行。定義・証明とも変更なし） -/

namespace Base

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


theorem diam_le_delta {S : Finset J} {a b : J} (ha : a ∈ S) (hb : b ∈ S) :
    P.d a b ≤ P.δ S := by
  rw [← delta_pair]
  exact P.delta_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    ⟨a, by simp⟩


end SpectralPoint

/-! 以下も写し（元：TensorExtend.lean） -/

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


/-! ## 新規：上界・閉性・コンパクト性 -/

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

theorem F_add_le {n : J → ℕ} (T S : Tensor K n) : P.F (T + S) ≤ P.F T + P.F S := by
  haveI := P.nonempty_J
  rw [← P.add]
  exact P.mono _ _ (restricts_add_dsum T S)

theorem F_sum_le {ι : Type*} (s : Finset ι) {n : J → ℕ} (f : ι → Tensor K n) :
    P.F (∑ x ∈ s, f x) ≤ ∑ x ∈ s, P.F (f x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [P.zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.F_add_le _ _).trans (by linarith)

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

theorem delta_nonneg (S : Finset J) : 0 ≤ P.δ S :=
  Real.logb_nonneg one_lt_two (P.F_diag_ge_one' _ one_le_two)

theorem delta_le_one (S : Finset J) : P.δ S ≤ 1 := by
  unfold δ
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

end SpectralPoint

/-! ### 写し（元：TensorExtend.lean、1226〜1235・1250〜1266・1268〜1288・1335〜1338・1527〜1535 行。
定義は変更なし。`Restricts.tprod` の証明中の名前の修飾 `DIMENTION.TensorExtend.tprod` だけを
この名前空間の `DIMENTION.TensorStrassen.Base.tprod` に置き換えた） -/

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
  simp only [DIMENTION.TensorStrassen.Base.tprod, hA, hB, Finset.sum_mul_sum, prodSplit_s,
    Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- 局所写像を「値で同じ添字」へ送る形の付け替え（形が数として等しいとき）。 -/
theorem restricts_of_cast {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (hn : ∀ j, n' j = n j) (h : ∀ i', T' i' = T (fun j => Fin.cast (hn j) (i' j))) :
    Restricts T' T := restricts_of_comp T' T _ h

/-- 形の冪：`pshape n m j = n j ^ m`（再帰で定義して型の付け替えを避ける）。 -/
def pshape (n : J → ℕ) : ℕ → J → ℕ
  | 0 => fun _ => 1
  | m + 1 => fun j => pshape n m j * n j

/-- テンソル冪 `T^{⊗m}`。 -/
def tpow {n : J → ℕ} (T : Tensor K n) : (m : ℕ) → Tensor K (pshape n m)
  | 0 => unitT K
  | m + 1 => tprod (tpow T m) T

end Base

/-! ## 新規：テンソルの半環・Strassen 前順序・スペクトルの同一視・テンソルの双対定理 -/

section TensorSemiring

open Base Duality Finset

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
    (fun i' => by simp only [Base.tprod, Equiv.symm_apply_apply]; rw [mul_comm])

theorem tprod_assoc_restricts {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod (tprod T S) U) (tprod T (tprod S U)) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
        (finProdFinEquiv.symm x).2)))
    (fun i' => by simp only [Base.tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem tprod_assoc_restricts' {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod T (tprod S U)) (tprod (tprod T S) U) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))
    (fun i' => by simp only [Base.tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem unit_tprod_restricts {n : J → ℕ} (T : Tensor K n) : Restricts (tprod (unitT K) T) T :=
  restricts_of_comp _ _ (fun j x => (finProdFinEquiv.symm x).2)
    (fun i' => by simp only [Base.tprod, unitT, one_mul])

theorem restricts_unit_tprod {n : J → ℕ} (T : Tensor K n) : Restricts T (tprod (unitT K) T) :=
  restricts_of_comp _ _ (fun j x => finProdFinEquiv ((0 : Fin 1), x))
    (fun i' => by simp only [Base.tprod, unitT, one_mul, Equiv.symm_apply_apply])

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
    simp only [Base.tprod]
    rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
      fun j => Fin.castAdd (p j) (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).2 from
        funext fun j => by rw [distL_symm_left _ (hL j)],
      show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
      fun j => (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).1 from
        funext fun j => by rw [distL_symm_left _ (hL j)], dsum_castAdd]
  · by_cases hR : ∀ j, n j * m j ≤ (i' j : ℕ)
    · rw [dsum_right _ _ _ hR]
      have hR' : ∀ j, ¬ (i' j : ℕ) < n j * m j := fun j => not_lt.mpr (hR j)
      simp only [Base.tprod]
      rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
        fun j => Fin.natAdd (m j) (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).2 from
          funext fun j => by rw [distL_symm_right _ (hR' j)],
        show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
        fun j => (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).1 from
          funext fun j => by rw [distL_symm_right _ (hR' j)], dsum_natAdd]
    · rw [dsum_mixed _ _ _ hL hR]
      simp only [Base.tprod]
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
  simp only [Base.tprod]
  by_cases hL : ∀ j, ((finProdFinEquiv.symm (i' j)).2 : ℕ) < m j
  · rw [dsum_left _ _ _ hL]
    rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.castAdd (n j * p j)
      (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1, ⟨_, hL j⟩)) from
        funext fun j => distR_left _ (hL j), dsum_castAdd]
    simp only [Base.tprod, Equiv.symm_apply_apply]
  · by_cases hR : ∀ j, m j ≤ ((finProdFinEquiv.symm (i' j)).2 : ℕ)
    · rw [dsum_right _ _ _ hR]
      rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.natAdd (n j * m j)
        (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1,
          ⟨((finProdFinEquiv.symm (i' j)).2 : ℕ) - m j,
            by have := ((finProdFinEquiv.symm (i' j)).2).2; have := hR j; omega⟩)) from
          funext fun j => distR_right _ (not_lt.mpr (hR j)), dsum_natAdd]
      simp only [Base.tprod, Equiv.symm_apply_apply]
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
      simp only [Base.diag, unitT]
      rw [if_pos]
      intro j _ k _
      have h1 := a3 j; have h2 := a3 k; have h3 := (i j).2; have h4 := (i k).2
      have := hs j; have := hs k
      simp only [Fin.val_cast]; omega
    · rw [dsum_mixed _ _ _ a1 a3]
      simp only [Base.diag]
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
  fun _ _ ha _ _ hb => ⟨Base.Restricts.tprod ha.1 hb.1, Base.Restricts.tprod ha.2 hb.2⟩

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
  Quotient.inductionOn a fun a => mk_eq_zero_of _ (fun i => by simp [Base.tprod, zeroT])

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
  Quotient.inductionOn₃ a b c fun _ _ c h => Base.Restricts.tprod h (restricts_refl c.2)

theorem tle_add_left {a b : TClass K J} (c : TClass K J) (h : TLe a b) : TLe (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact tle_add_right c h

theorem zero_tle (a : TClass K J) : TLe 0 a :=
  Quotient.inductionOn a fun _ => restricts_of_zero _ _ (fun _ => rfl)

/-! ### スペクトル点からの準同型 -/

/-- 土台のスペクトル点から作る類の上の半環準同型。 -/
noncomputable def Base.SpectralPoint.toHom (P : SpectralPoint K J) : TClass K J →+* ℝ where
  toFun := Quotient.lift (fun a : Idx K J => P.F a.2)
    (fun _ _ h => le_antisymm (P.mono _ _ h.1) (P.mono _ _ h.2))
  map_one' := P.unit
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => P.mul a.2 b.2
  map_zero' := P.zero _
  map_add' a b := Quotient.inductionOn₂ a b fun a b => P.add a.2 b.2

theorem Base.SpectralPoint.toHom_mk (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) :
    P.toHom (tmk T) = P.F T := rfl

theorem Base.SpectralPoint.toHom_mono (P : SpectralPoint K J) {a b : TClass K J} :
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

theorem Base.SpectralPoint.toHom_mem (P : SpectralPoint K J) :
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

open Base Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 写し（元：TensorExtend.lean、`section Extend` の `extShape`・`embed`・`Extends`。定義は変更なし） -/

/-- 新しい者 `none` では次元 1、古い者 `some j` では `n j`。 -/
def extShape (n : J → ℕ) : Option J → ℕ := fun o => Option.elim o 1 n

/-- 原典の `ι`：新しい者に自明な脚を付ける。 -/
def embed {n : J → ℕ} (T : Tensor K n) : Tensor K (extShape n) := fun i => T (fun j => i (some j))

/-- 延長（原典 284–285 行）：すべての古いテンソルで `P'(ι T) = P(T)`。 -/
def Extends (P' : SpectralPoint K (Option J)) (P : SpectralPoint K J) : Prop :=
  ∀ {n : J → ℕ} (T : Tensor K n), P'.F (embed T) = P.F T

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
    merge x (Base.tprod T' S') i =
      Base.tprod (merge x T') (merge x S') (fun j => mulIdxEquiv x n' m' j (i j)) := by
  simp only [merge, Base.tprod]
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
    (S' : Tensor K m') : P.F (merge x (Base.tprod T' S')) = P.F (merge x T') * P.F (merge x S') := by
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
    P.F (merge x (Base.diag K ({some x, none} : Finset (Option J)) q)) = 1 := by
  apply le_antisymm
  · have h := P.mono _ _ (restricts_unit_of_local x (fun j hj => by simp [diagShape, hj])
      (merge x (Base.diag K ({some x, none} : Finset (Option J)) q)))
    rwa [P.unit] at h
  · have h := P.mono _ _ (unit_restricts_of_entry
      (merge x (Base.diag K ({some x, none} : Finset (Option J)) q))
      (fun j => ⟨0, Nat.mul_pos (diagShape_pos _ hq _) (diagShape_pos _ (diagShape_pos _ hq _) _)⟩)
      (by
        simp only [merge, Base.diag]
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
    merge z (Base.diag K ({none, some w} : Finset (Option J)) q) i =
      Base.diag K ({z, w} : Finset J) q (fun j => finCongr (mshape_diag_other hzw q j) (i j)) := by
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
  simp only [merge, Base.diag]
  by_cases h : (i z : ℕ) = (i w : ℕ)
  · rw [if_pos (e1.mpr h), if_pos (e2.mpr h)]
  · rw [if_neg (mt e1.mp h), if_neg (mt e2.mp h)]

/-- 新しい者と他の当事者 `w` の線は、合流すると `z` と `w` の線。 -/
theorem F_merge_diag_other (P : SpectralPoint K J) {z w : J} (hzw : z ≠ w) (q : ℕ) :
    P.F (merge z (Base.diag K ({none, some w} : Finset (Option J)) q)) =
      P.F (Base.diag K ({z, w} : Finset J) q) :=
  F_eq_of_equiv' P _ _ (fun j => finCongr (mshape_diag_other hzw q j)) (merge_diag_other_apply hzw q)

theorem d_comm' (P : SpectralPoint K J) (a b : J) : P.d a b = P.d b a := by
  unfold SpectralPoint.d wire
  rw [Finset.pair_comm]

theorem mergePoint_d_new_self (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d (some x) none = 0 := by
  show Real.logb 2 (P.F (merge x (Base.diag K ({some x, none} : Finset (Option J)) 2))) = 0
  rw [F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_self_new (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d none (some x) = 0 := by
  show Real.logb 2 (P.F (merge x (Base.diag K ({none, some x} : Finset (Option J)) 2))) = 0
  rw [Finset.pair_comm, F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_new_other (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d none (some y) = P.d x y := by
  show Real.logb 2 (P.F (merge x (Base.diag K ({none, some y} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (Base.diag K ({x, y} : Finset J) 2))
  rw [F_merge_diag_other P hxy 2]

theorem mergePoint_d_other_new (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d (some y) none = P.d x y := by
  show Real.logb 2 (P.F (merge x (Base.diag K ({some y, none} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (Base.diag K ({x, y} : Finset J) 2))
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

open Base Duality Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 写し（元：TensorExtend.lean、`tprod_eq_sum`〜`wire_join`。定義は変更なし） -/

theorem tprod_eq_sum {n m : J → ℕ} {σ τ : Type*} (T : Tensor K n) (S : Tensor K m)
    (t : Finset σ) (t' : Finset τ) (v : σ → ∀ j, Fin (n j) → K) (w : τ → ∀ j, Fin (m j) → K)
    (hT : ∀ i, T i = ∑ s ∈ t, ∏ j, v s j (i j)) (hS : ∀ i, S i = ∑ u ∈ t', ∏ j, w u j (i j))
    (i : ∀ j, Fin (n j * m j)) :
    tprod T S i = ∑ p ∈ t ×ˢ t', ∏ j, (v p.1 j (finProdFinEquiv.symm (i j)).1 *
      w p.2 j (finProdFinEquiv.symm (i j)).2) := by
  unfold Base.tprod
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

/-! ### 写し（元：TensorExtend.lean、`optEquiv`〜`unit_embed_restricts` と `wire_apply`・
`extShape_wire`・`embed_wire_restricts`。定義は変更なし。証明の変更は 2 か所だけ：
`Restricts.embed` の `DIMENTION.TensorExtend.embed` を `DIMENTION.TensorStrassen.embed` に、
`wire_apply` の `unfold wire diag; ... pair_cond` を `unfold Base.wire Base.diag; ... pair_cond_iff`（このファイルの同じ主張）に） -/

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
  simp only [DIMENTION.TensorStrassen.embed, Fintype.prod_option, one_mul]
  rw [hA]
  rfl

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

theorem wire_apply (a b : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q f = if (f a : ℕ) = f b then 1 else 0 := by
  unfold Base.wire Base.diag; exact if_congr (pair_cond_iff a b _) rfl rfl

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
    Restricts (embed (Base.diag K (univ : Finset J) L)) (Base.diag K (univ : Finset (Option J)) L) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hsh : ∀ j, extShape (diagShape (univ : Finset J) L) (some j) =
      diagShape (univ : Finset (Option J)) L (some j) := fun j => by simp [extShape, diagShape]
  refine ⟨fun o => match o with
    | none => fun _ _ => 1
    | some j => fun a b => if b = Fin.cast (hsh j) a then 1 else 0, fun i' => ?_⟩
  rw [contract_of_sum (Base.diag K (univ : Finset (Option J)) L) (range L)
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
      show P.F (merge y (Base.diag K ({some x, none} : Finset (Option J)) 2)) = D
      rw [Finset.pair_comm, F_merge_diag_other P (Ne.symm hxy) 2, hD]
      unfold wire; rw [Finset.pair_comm]
    have e2 : (mergePoint P y).toHom (tmk (wire K none (some y) 2)) = 1 := by
      show P.F (merge y (Base.diag K ({none, some y} : Finset (Option J)) 2)) = 1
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
      show P.F (merge x (Base.diag K ({some x, none} : Finset (Option J)) 2)) = 1
      rw [F_merge_diag_self P x one_le_two]
    have e2 : (mergePoint P x).toHom (tmk (wire K none (some y) 2)) = D := by
      show P.F (merge x (Base.diag K ({none, some y} : Finset (Option J)) 2)) = D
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
  refine ⟨Nat.cast_nonneg _, _, Base.diag K (univ : Finset J) L, ?_, ?_⟩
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

end DIMENTION.TensorStrassen
