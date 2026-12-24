import Mathlib

/-!
# BookShared

「本」`Book`（足 3 本の星型の木と直線の ℓ2 積）の全体の上に、仮定の束 `Shared dist δ` を満たす
`δ` を具体的に作る（`shared_book`）。先端 3 点での値は `2√2·h`（`bookδ_tips`）。

## 定義
点 `x` を（ページ `pg x`、背からの距離 `r x ≥ 0`、高さ `y x`）で表す。背の上端 `v : ℝ` に対し
`F S v = v + ½ ∫₀^π Σ_i sup_{x ∈ S, pg x = i} (r x cos θ + (y x − v) sin θ)⁺ dθ`。
`δ S = ⨅ v, F S v + ⨅ w, F' S w`（`F'` は高さの符号を反転したもの、`w = −`下端）。`δ ∅ = 0`。

SHARED_NOTES.md §1.1 の計算形 `min_{J ⊇ J₁(S)} [Σ_i W(S_i ∪ ∂J) − 2|J|]` を支持関数で書き、上端と
下端に分けたもの。違いは、制約 `J ⊇ J₁(S)` を外し、上端と下端の大小も問わないこと。
値が記録の δ\* と一致することは Lean では示していない。

## 証明の筋
* (S2)：`(S, v)` の束の上で `F` が劣モジュラ（方向ごと・ページごと）で、`v` の下限を取っても残る。
* (S3) の下界：`(p)⁺ + (q)⁺ ≥ max p q` と、`∫₀^π |a cos + b sin| = 2√(a² + b²)`。
* (S4)：一つの閉ページに入る 3 点は直接計算。残りは測地線が背を横切る点を足して (S2) で貼る。
-/

set_option linter.unusedSectionVars false

namespace DIMENTION.BookShared

open Real Finset

/-! ## 仮定の束（写し） -/

/-- 写し（元：OmegaBound.lean の `Shared`）。 -/
structure Shared {X : Type*} [DecidableEq X] (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-! ## 半周の積分 -/

theorem intMono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, 0 ≤ sin θ → f θ ≤ g θ) : ∫ θ in (0 : ℝ)..π, f θ ≤ ∫ θ in (0 : ℝ)..π, g θ :=
  intervalIntegral.integral_mono_on pi_pos.le (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun θ hθ => h θ (sin_nonneg_of_mem_Icc hθ)

theorem intAdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..π, (f θ + g θ) = (∫ θ in (0 : ℝ)..π, f θ) + ∫ θ in (0 : ℝ)..π, g θ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem intRefl (f : ℝ → ℝ) : ∫ θ in (0 : ℝ)..π, f (π - θ) = ∫ θ in (0 : ℝ)..π, f θ := by
  rw [intervalIntegral.integral_comp_sub_left f π]; simp

theorem int_lin (a b : ℝ) : ∫ θ in (0 : ℝ)..π, (a * cos θ + b * sin θ) = 2 * b := by
  rw [intAdd (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  simp; ring

theorem int_abs_cos (t : ℝ) : ∫ θ in t..(t + π), |cos θ| = 2 := by
  have hp : Function.Periodic (fun θ => |cos θ|) π := fun θ => by simp [cos_add_pi]
  have hpi := pi_pos
  rw [hp.intervalIntegral_add_eq t (-(π / 2)), show -(π / 2) + π = π / 2 by ring,
    intervalIntegral.integral_congr (g := cos)]
  · rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num
  · intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hθ)

/-- 半周の射影の長さの積分。 -/
theorem int_abs (a b : ℝ) :
    ∫ θ in (0 : ℝ)..π, |a * cos θ + b * sin θ| = 2 * √(a ^ 2 + b ^ 2) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hn : ‖z‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h0 : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  have h : ∀ θ, |a * cos θ + b * sin θ| = ‖z‖ * |cos (θ - z.arg)| := by
    intro θ
    rw [← abs_norm z, ← abs_mul, cos_sub]
    congr 1
    linear_combination (-cos θ) * h0 - sin θ * h1
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |cos θ|),
    show π - z.arg = (0 - z.arg) + π by ring, int_abs_cos, hn]
  ring

theorem max_half (p q : ℝ) : max p q = (p + q) / 2 + |p - q| / 2 := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem int_max (a b c d : ℝ) :
    ∫ θ in (0 : ℝ)..π, max (a * cos θ + b * sin θ) (c * cos θ + d * sin θ) =
      b + d + √((a - c) ^ 2 + (b - d) ^ 2) := by
  have h : ∀ θ, max (a * cos θ + b * sin θ) (c * cos θ + d * sin θ) =
      ((a + c) / 2 * cos θ + (b + d) / 2 * sin θ) +
        1 / 2 * |(a - c) * cos θ + (b - d) * sin θ| := by
    intro θ
    rw [show (a - c) * cos θ + (b - d) * sin θ =
      (a * cos θ + b * sin θ) - (c * cos θ + d * sin θ) by ring, max_half]
    ring
  simp only [h]
  rw [intAdd (by fun_prop) (by fun_prop), int_lin, intervalIntegral.integral_const_mul, int_abs]
  ring

theorem max3_add (p q r : ℝ) :
    max (max p q) r + max (max (-p) (-q)) (-r) = 1 / 2 * |p - q| + 1 / 2 * |q - r|
      + 1 / 2 * |r - p| := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3, neg_le_neg_iff,
      sup_of_le_left, sup_of_le_right] <;> linarith

/-- 3 つの線形関数の最大の、上半分と下半分の和は三角形の周長。 -/
theorem int_max3 (a b c a' b' c' : ℝ) :
    (∫ θ in (0 : ℝ)..π, max (max (a * cos θ + a' * sin θ) (b * cos θ + b' * sin θ))
        (c * cos θ + c' * sin θ)) +
      (∫ θ in (0 : ℝ)..π, max (max (a * cos θ + -a' * sin θ) (b * cos θ + -b' * sin θ))
        (c * cos θ + -c' * sin θ)) =
      √((a - b) ^ 2 + (a' - b') ^ 2) + √((b - c) ^ 2 + (b' - c') ^ 2)
        + √((c - a) ^ 2 + (c' - a') ^ 2) := by
  rw [← intRefl (fun θ => max (max (a * cos θ + -a' * sin θ) (b * cos θ + -b' * sin θ))
        (c * cos θ + -c' * sin θ)), ← intAdd (by fun_prop) (by fun_prop)]
  have h : ∀ θ, max (max (a * cos θ + a' * sin θ) (b * cos θ + b' * sin θ))
        (c * cos θ + c' * sin θ) + max (max (a * cos (π - θ) + -a' * sin (π - θ))
          (b * cos (π - θ) + -b' * sin (π - θ))) (c * cos (π - θ) + -c' * sin (π - θ)) =
      (1 / 2 * |(a - b) * cos θ + (a' - b') * sin θ| + 1 / 2 * |(b - c) * cos θ + (b' - c') * sin θ|)
        + 1 / 2 * |(c - a) * cos θ + (c' - a') * sin θ| := by
    intro θ
    have e := max3_add (a * cos θ + a' * sin θ) (b * cos θ + b' * sin θ) (c * cos θ + c' * sin θ)
    rw [cos_pi_sub, sin_pi_sub]
    convert e using 3 <;> ring_nf
  simp only [h]
  rw [intAdd (by fun_prop) (by fun_prop), intAdd (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul, int_abs]
  ring

/-! ## `F` と `δ` の定義 -/

section Core

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ページ `i` の、背の上端 `v` に対する方向 `θ` の「はみ出し」：
`sup_{x ∈ S, pg x = i} (r x cos θ + (y x − v) sin θ)⁺`。 -/
noncomputable def ex (pg : X → ι) (r y : X → ℝ) (S : Finset X) (v : ℝ) (i : ι) (θ : ℝ) : NNReal :=
  S.sup fun x => if pg x = i then Real.toNNReal (r x * cos θ + (y x - v) * sin θ) else 0

/-- 上半分の値段（背の上端 `v` を決めたとき）。 -/
noncomputable def F (pg : X → ι) (r y : X → ℝ) (S : Finset X) (v : ℝ) : ℝ :=
  v + 1 / 2 * ∫ θ in (0 : ℝ)..π, ∑ i, (ex pg r y S v i θ : ℝ)

/-- 上半分の値段。 -/
noncomputable def G (pg : X → ι) (r y : X → ℝ) (S : Finset X) : ℝ := ⨅ v : ℝ, F pg r y S v

/-- 共有の値段：上半分 ＋ 下半分（高さの符号を反転した上半分）。空集合では 0。 -/
noncomputable def shade (pg : X → ι) (r y : X → ℝ) (S : Finset X) : ℝ :=
  if S.Nonempty then G pg r y S + G pg r (fun x => -y x) S else 0

variable {pg : X → ι} {r y : X → ℝ}

theorem ex_le {S : Finset X} {v : ℝ} {i : ι} {θ c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, pg x = i → r x * cos θ + (y x - v) * sin θ ≤ c) :
    (ex pg r y S v i θ : ℝ) ≤ c := by
  have : ex pg r y S v i θ ≤ ⟨c, hc⟩ := by
    refine Finset.sup_le fun x hx => ?_
    split_ifs with hi
    · exact Real.toNNReal_le_iff_le_coe.mpr (h x hx hi)
    · exact bot_le
  exact_mod_cast this

theorem le_ex {S : Finset X} {v : ℝ} {i : ι} {θ : ℝ} {x : X} (hx : x ∈ S) (hi : pg x = i) :
    r x * cos θ + (y x - v) * sin θ ≤ (ex pg r y S v i θ : ℝ) := by
  have : (if pg x = i then Real.toNNReal (r x * cos θ + (y x - v) * sin θ) else 0)
      ≤ ex pg r y S v i θ :=
    Finset.le_sup (f := fun x => if pg x = i then
      Real.toNNReal (r x * cos θ + (y x - v) * sin θ) else 0) hx
  rw [if_pos hi] at this
  exact Real.toNNReal_le_iff_le_coe.mp this

theorem ex_cont (S : Finset X) (v : ℝ) (i : ι) :
    Continuous fun θ => (ex pg r y S v i θ : ℝ) := by
  refine NNReal.continuous_coe.comp ?_
  unfold ex
  refine Continuous.finset_sup_apply fun x _ => ?_
  split_ifs
  · exact continuous_real_toNNReal.comp (by fun_prop)
  · exact continuous_const

theorem sum_cont (S : Finset X) (v : ℝ) :
    Continuous fun θ => ∑ i, (ex pg r y S v i θ : ℝ) :=
  continuous_finsetSum _ fun i _ => ex_cont S v i

theorem le_F {S : Finset X} {x : X} (hx : x ∈ S) (v : ℝ) : y x ≤ F pg r y S v := by
  have h := intMono (f := fun θ => r x * cos θ + (y x - v) * sin θ) (by fun_prop)
    (sum_cont (pg := pg) (r := r) (y := y) S v) fun θ _ => (le_ex hx rfl).trans
      (Finset.single_le_sum (f := fun i => (ex pg r y S v i θ : ℝ))
        (fun i _ => NNReal.coe_nonneg _) (mem_univ (pg x)))
  rw [int_lin] at h
  unfold F
  linarith

theorem bdd {S : Finset X} (hS : S.Nonempty) : BddBelow (Set.range (F pg r y S)) := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨y x, by rintro _ ⟨v, rfl⟩; exact le_F hx v⟩

theorem G_mono {S T : Finset X} (hS : S.Nonempty) (h : S ⊆ T) : G pg r y S ≤ G pg r y T := by
  refine ciInf_mono (bdd hS) fun v => ?_
  have := intMono (sum_cont (pg := pg) (r := r) (y := y) S v)
    (sum_cont (pg := pg) (r := r) (y := y) T v) fun θ _ => Finset.sum_le_sum fun i _ =>
      ex_le (NNReal.coe_nonneg _) fun x hx hi => le_ex (h hx) hi
  unfold F
  linarith

/-! ## 劣モジュラ性 -/

section Submod

variable [DecidableEq X]

theorem ex_submod_aux (A B : Finset X) {v w : ℝ} (hvw : v ≤ w) (i : ι) {θ : ℝ} (hs : 0 ≤ sin θ) :
    (ex pg r y (A ∪ B) w i θ : ℝ) + ex pg r y (A ∩ B) v i θ ≤
      ex pg r y A v i θ + ex pg r y B w i θ := by
  have hΔ : 0 ≤ (w - v) * sin θ := mul_nonneg (by linarith) hs
  have hA := NNReal.coe_nonneg (ex pg r y A v i θ)
  have hB := NNReal.coe_nonneg (ex pg r y B w i θ)
  have h1 : (ex pg r y (A ∪ B) w i θ : ℝ) ≤
      max ((ex pg r y A v i θ : ℝ) - (w - v) * sin θ) (ex pg r y B w i θ) := by
    refine ex_le (hB.trans (le_max_right _ _)) fun x hx hi => ?_
    rcases Finset.mem_union.mp hx with h | h
    · have := le_ex (r := r) (y := y) (v := v) (θ := θ) h hi
      exact le_trans (by linarith) (le_max_left _ _)
    · exact (le_ex h hi).trans (le_max_right _ _)
  have h2 : (ex pg r y (A ∩ B) v i θ : ℝ) ≤ ex pg r y A v i θ :=
    ex_le hA fun x hx hi => le_ex (Finset.mem_inter.mp hx).1 hi
  have h3 : (ex pg r y (A ∩ B) v i θ : ℝ) ≤ ex pg r y B w i θ + (w - v) * sin θ := by
    refine ex_le (by linarith) fun x hx hi => ?_
    have := le_ex (r := r) (y := y) (v := w) (θ := θ) (Finset.mem_inter.mp hx).2 hi
    linarith
  rcases le_max_iff.mp h1 with h | h <;> linarith

theorem F_submod_aux (A B : Finset X) {v w : ℝ} (hvw : v ≤ w) :
    F pg r y (A ∪ B) w + F pg r y (A ∩ B) v ≤ F pg r y A v + F pg r y B w := by
  have h := intMono
    (f := fun θ => ∑ i, (ex pg r y (A ∪ B) w i θ : ℝ) + ∑ i, (ex pg r y (A ∩ B) v i θ : ℝ))
    (g := fun θ => ∑ i, (ex pg r y A v i θ : ℝ) + ∑ i, (ex pg r y B w i θ : ℝ))
    ((sum_cont _ _).add (sum_cont _ _)) ((sum_cont _ _).add (sum_cont _ _))
    fun θ hθ => by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => ex_submod_aux A B hvw i hθ
  rw [intAdd (sum_cont _ _) (sum_cont _ _), intAdd (sum_cont _ _) (sum_cont _ _)] at h
  unfold F
  linarith

theorem G_submod {A B : Finset X} (h : (A ∩ B).Nonempty) :
    G pg r y (A ∪ B) + G pg r y (A ∩ B) ≤ G pg r y A + G pg r y B := by
  have hU : (A ∪ B).Nonempty := h.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
  refine le_ciInf_add_ciInf fun v w => ?_
  rcases le_total v w with hvw | hvw
  · exact (add_le_add (ciInf_le (bdd hU) w) (ciInf_le (bdd h) v)).trans (F_submod_aux A B hvw)
  · have := F_submod_aux (pg := pg) (r := r) (y := y) B A hvw
    rw [Finset.union_comm, Finset.inter_comm] at this
    have := add_le_add (ciInf_le (bdd (pg := pg) (r := r) (y := y) hU) v)
      (ciInf_le (bdd (pg := pg) (r := r) (y := y) h) w)
    unfold G
    linarith

end Submod

/-! ## 2 点の下界 -/

theorem F_pair_same {S : Finset X} {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : pg a = pg b)
    (v : ℝ) : (y a + y b + √((r a - r b) ^ 2 + (y a - y b) ^ 2)) / 2 ≤ F pg r y S v := by
  have h := intMono (f := fun θ => max (r a * cos θ + (y a - v) * sin θ)
      (r b * cos θ + (y b - v) * sin θ)) (by fun_prop)
    (sum_cont (pg := pg) (r := r) (y := y) S v) fun θ _ =>
      (max_le (le_ex ha hab) (le_ex hb rfl)).trans
      (Finset.single_le_sum (f := fun i => (ex pg r y S v i θ : ℝ))
        (fun i _ => NNReal.coe_nonneg _) (mem_univ (pg b)))
  rw [int_max, show y a - v - (y b - v) = y a - y b by ring] at h
  unfold F
  linarith

theorem F_pair_diff {S : Finset X} {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : pg a ≠ pg b)
    (v : ℝ) : (y a + y b + √((r a + r b) ^ 2 + (y a - y b) ^ 2)) / 2 ≤ F pg r y S v := by
  have h1 : (∫ θ in (0 : ℝ)..π, (ex pg r y S v (pg a) θ : ℝ)) +
      ∫ θ in (0 : ℝ)..π, (ex pg r y S v (pg b) θ : ℝ) ≤
      ∫ θ in (0 : ℝ)..π, ∑ i, (ex pg r y S v i θ : ℝ) := by
    rw [← intAdd (ex_cont _ _ _) (ex_cont _ _ _)]
    refine intMono ((ex_cont _ _ _).add (ex_cont _ _ _)) (sum_cont S v) fun θ _ => ?_
    rw [← Finset.sum_pair (f := fun i => (ex pg r y S v i θ : ℝ)) hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => NNReal.coe_nonneg _
  have hc : Continuous fun θ => (ex pg r y S v (pg b) (π - θ) : ℝ) :=
    (ex_cont S v (pg b)).comp (by fun_prop : Continuous fun θ : ℝ => π - θ)
  rw [← intRefl (fun θ => (ex pg r y S v (pg b) θ : ℝ)), ← intAdd (ex_cont _ _ _) hc] at h1
  have h2 := intMono (f := fun θ => max (r a * cos θ + (y a - v) * sin θ)
      (-r b * cos θ + (y b - v) * sin θ))
    (g := fun θ => (ex pg r y S v (pg a) θ : ℝ) + ex pg r y S v (pg b) (π - θ))
    (by fun_prop) ((ex_cont S v (pg a)).add hc)
    fun θ _ => by
      have e1 := le_ex (pg := pg) (r := r) (y := y) (v := v) (θ := θ) ha rfl
      have e2 := le_ex (pg := pg) (r := r) (y := y) (v := v) (θ := π - θ) hb rfl
      rw [cos_pi_sub, sin_pi_sub] at e2
      have p1 := NNReal.coe_nonneg (ex pg r y S v (pg a) θ)
      have p2 := NNReal.coe_nonneg (ex pg r y S v (pg b) (π - θ))
      exact max_le (by linarith) (by linarith)
  rw [int_max, show y a - v - (y b - v) = y a - y b by ring,
    show r a - -r b = r a + r b by ring] at h2
  unfold F
  linarith

/-! ## 一つの閉ページに入る 3 点の上界 -/

section Tri

variable [DecidableEq X]

theorem F_page {a b c : X} {i : ι} {v : ℝ}
    (h : ∀ x ∈ ({a, b, c} : Finset X), pg x = i ∨ (r x = 0 ∧ y x ≤ v)) :
    F pg r y {a, b, c} v ≤ 1 / 2 * ∫ θ in (0 : ℝ)..π,
      max (max (max (r a * cos θ + y a * sin θ) (r b * cos θ + y b * sin θ))
        (r c * cos θ + y c * sin θ)) (0 * cos θ + v * sin θ) := by
  have key := intMono (sum_cont (pg := pg) (r := r) (y := y) {a, b, c} v)
    (g := fun θ => max (max (max (r a * cos θ + y a * sin θ) (r b * cos θ + y b * sin θ))
        (r c * cos θ + y c * sin θ)) (0 * cos θ + v * sin θ) + (0 * cos θ + -v * sin θ))
    (by fun_prop) fun θ hs => by
      rw [Finset.sum_eq_single i]
      · refine ex_le ?_ fun x hx _ => ?_
        · have := le_max_right (max (max (r a * cos θ + y a * sin θ) (r b * cos θ + y b * sin θ))
            (r c * cos θ + y c * sin θ)) (0 * cos θ + v * sin θ)
          linarith
        · suffices r x * cos θ + y x * sin θ ≤ max (max (max (r a * cos θ + y a * sin θ)
              (r b * cos θ + y b * sin θ)) (r c * cos θ + y c * sin θ)) (0 * cos θ + v * sin θ) by
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp
      · intro j _ hj
        refine le_antisymm (ex_le le_rfl fun x hx hx' => ?_) (NNReal.coe_nonneg _)
        rcases h x hx with e | ⟨e1, e2⟩
        · exact absurd (hx'.symm.trans e) hj
        · rw [e1]
          have := mul_nonneg (sub_nonneg.mpr e2) hs
          linarith
      · intro hi; exact absurd (mem_univ i) hi
  rw [intAdd (by fun_prop) (by fun_prop), int_lin] at key
  unfold F
  linarith

theorem G_page {a b c : X} {i : ι} (h : ∀ x ∈ ({a, b, c} : Finset X), pg x = i ∨ r x = 0) :
    G pg r y {a, b, c} ≤ 1 / 2 * ∫ θ in (0 : ℝ)..π,
      max (max (r a * cos θ + y a * sin θ) (r b * cos θ + y b * sin θ))
        (r c * cos θ + y c * sin θ) := by
  have hne : ({a, b, c} : Finset X).Nonempty := ⟨a, by simp⟩
  by_cases hsp : (({a, b, c} : Finset X).filter fun x => r x = 0).Nonempty
  · -- 背の点がある：上端を背の点の高さの最大に取る
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ y hsp
    rw [Finset.mem_filter] at hs
    refine (ciInf_le (bdd hne) (y s)).trans ((F_page (i := i) fun x hx => ?_).trans ?_)
    · rcases h x hx with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, hmax x (Finset.mem_filter.mpr ⟨hx, e⟩)⟩
    · refine mul_le_mul_of_nonneg_left (intMono (by fun_prop) (by fun_prop) fun θ _ => ?_)
        (by norm_num)
      refine max_le le_rfl ?_
      obtain ⟨h1, h2⟩ := hs
      rw [← h2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> simp
  · -- 背の点が無い：上端を下へ送る
    have hall : ∀ x ∈ ({a, b, c} : Finset X), pg x = i := fun x hx =>
      (h x hx).resolve_right fun e => hsp ⟨x, Finset.mem_filter.mpr ⟨hx, e⟩⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set m : ℝ := r a ^ 2 / (2 * ε) with hm
    have hm0 : 0 ≤ m := by positivity
    refine (ciInf_le (bdd hne) (y a - m)).trans
      ((F_page (i := i) fun x hx => Or.inl (hall x hx)).trans ?_)
    have e1 := intMono (f := fun θ => max (max (max (r a * cos θ + y a * sin θ)
          (r b * cos θ + y b * sin θ)) (r c * cos θ + y c * sin θ))
          (0 * cos θ + (y a - m) * sin θ))
        (g := fun θ => max (max (r a * cos θ + y a * sin θ) (r b * cos θ + y b * sin θ))
          (r c * cos θ + y c * sin θ) + (max (r a * cos θ + y a * sin θ)
            (0 * cos θ + (y a - m) * sin θ) + (-r a * cos θ + -y a * sin θ)))
        (by fun_prop) (by fun_prop) fun θ _ => by
      have h1 : r a * cos θ + y a * sin θ ≤ max (max (r a * cos θ + y a * sin θ)
          (r b * cos θ + y b * sin θ)) (r c * cos θ + y c * sin θ) :=
        (le_max_left _ _).trans (le_max_left _ _)
      have h2 := le_max_left (r a * cos θ + y a * sin θ) (0 * cos θ + (y a - m) * sin θ)
      have h3 := le_max_right (r a * cos θ + y a * sin θ) (0 * cos θ + (y a - m) * sin θ)
      exact max_le (by linarith) (by linarith)
    rw [intAdd (by fun_prop) (by fun_prop), intAdd (by fun_prop) (by fun_prop), int_max,
      int_lin] at e1
    have e2 : √((r a - 0) ^ 2 + (y a - (y a - m)) ^ 2) ≤ m + ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : m * (2 * ε) = r a ^ 2 := div_mul_cancel₀ _ (by positivity)
      nlinarith [sq_nonneg ε]
    linarith

end Tri

/-! ## `Shared` の組み立て -/

section Assemble

variable [DecidableEq X]

theorem shade_of_mem {S : Finset X} {x : X} (hx : x ∈ S) :
    shade pg r y S = G pg r y S + G pg r (fun x => -y x) S := if_pos ⟨x, hx⟩

theorem shade_nonneg (S : Finset X) : 0 ≤ shade pg r y S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [shade]
  · rw [shade_of_mem hx]
    have h1 : y x ≤ G pg r y S := le_ciInf fun v => le_F hx v
    have h2 : -y x ≤ G pg r (fun x => -y x) S := le_ciInf fun v => le_F (y := fun x => -y x) hx v
    linarith

theorem shade_mono (S T : Finset X) (h : S ⊆ T) : shade pg r y S ≤ shade pg r y T := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [show shade pg r y (∅ : Finset X) = 0 by simp [shade]]
    exact shade_nonneg T
  · rw [shade_of_mem hx, shade_of_mem (h hx)]
    exact add_le_add (G_mono ⟨x, hx⟩ h) (G_mono ⟨x, hx⟩ h)

theorem shade_submod (A B : Finset X) (h : (A ∩ B).Nonempty) :
    shade pg r y (A ∪ B) + shade pg r y (A ∩ B) ≤ shade pg r y A + shade pg r y B := by
  have h1 := G_submod (pg := pg) (r := r) (y := y) h
  have h2 := G_submod (pg := pg) (r := r) (y := fun x => -y x) h
  obtain ⟨x, hx⟩ := h
  have hx' := Finset.mem_inter.mp hx
  rw [shade_of_mem hx, shade_of_mem hx'.1, shade_of_mem hx'.2,
    shade_of_mem (Finset.mem_union_left B hx'.1)]
  linarith

variable {d : X → X → ℝ}

theorem shade_pair_ge
    (hsame : ∀ a b, pg a = pg b → d a b = √((r a - r b) ^ 2 + (y a - y b) ^ 2))
    (hdiff : ∀ a b, pg a ≠ pg b → d a b = √((r a + r b) ^ 2 + (y a - y b) ^ 2)) (a b : X) :
    d a b ≤ shade pg r y {a, b} := by
  have ha : a ∈ ({a, b} : Finset X) := by simp
  have hb : b ∈ ({a, b} : Finset X) := by simp
  rw [shade_of_mem ha]
  have e : (-y a - -y b) ^ 2 = (y a - y b) ^ 2 := by ring
  by_cases h : pg a = pg b
  · have h1 := le_ciInf fun v => F_pair_same (r := r) (y := y) ha hb h v
    have h2 := le_ciInf fun v => F_pair_same (r := r) (y := fun x => -y x) ha hb h v
    simp only [e, ← hsame a b h] at h1 h2
    unfold G
    linarith
  · have h1 := le_ciInf fun v => F_pair_diff (r := r) (y := y) ha hb h v
    have h2 := le_ciInf fun v => F_pair_diff (r := r) (y := fun x => -y x) ha hb h v
    simp only [e, ← hdiff a b h] at h1 h2
    unfold G
    linarith

/-- 一つの閉ページに入る 3 点。 -/
theorem shade_page
    (hsame : ∀ a b, pg a = pg b → d a b = √((r a - r b) ^ 2 + (y a - y b) ^ 2))
    (hdiff : ∀ a b, pg a ≠ pg b → d a b = √((r a + r b) ^ 2 + (y a - y b) ^ 2)) {a b c : X} {i : ι}
    (h : ∀ x ∈ ({a, b, c} : Finset X), pg x = i ∨ r x = 0) :
    2 * shade pg r y {a, b, c} ≤ d a b + d b c + d c a := by
  have hd : ∀ x ∈ ({a, b, c} : Finset X), ∀ z ∈ ({a, b, c} : Finset X),
      d x z = √((r x - r z) ^ 2 + (y x - y z) ^ 2) := by
    intro x hx z hz
    by_cases e : pg x = pg z
    · exact hsame x z e
    · rw [hdiff x z e]
      rcases h x hx with h1 | h1
      · rcases h z hz with h2 | h2
        · exact absurd (h1.trans h2.symm) e
        · simp [h2]
      · simp [h1]
  have ha : a ∈ ({a, b, c} : Finset X) := by simp
  have hb : b ∈ ({a, b, c} : Finset X) := by simp
  have hc : c ∈ ({a, b, c} : Finset X) := by simp
  have h1 := G_page (y := y) h
  have h2 := G_page (y := fun x => -y x) h
  have h3 := int_max3 (r a) (r b) (r c) (y a) (y b) (y c)
  rw [shade_of_mem ha, hd a ha b hb, hd b hb c hc, hd c hc a ha]
  linarith

/-- 違うページの 2 点を結ぶ測地線が背を横切る点。 -/
theorem crossing (hr : ∀ x, 0 ≤ r x) (hsp : ∀ s : ℝ, ∃ p, r p = 0 ∧ y p = s)
    (hsame : ∀ a b, pg a = pg b → d a b = √((r a - r b) ^ 2 + (y a - y b) ^ 2))
    (hdiff : ∀ a b, pg a ≠ pg b → d a b = √((r a + r b) ^ 2 + (y a - y b) ^ 2)) {a b : X}
    (h : pg a ≠ pg b) : ∃ p, r p = 0 ∧ d a p + d p b ≤ d a b := by
  have h0 : ∀ x p, r p = 0 → d x p = √(r x ^ 2 + (y x - y p) ^ 2) := by
    intro x p hp
    by_cases e : pg x = pg p
    · rw [hsame x p e, hp, sub_zero]
    · rw [hdiff x p e, hp, add_zero]
  have h0' : ∀ x p, r p = 0 → d p x = √(r x ^ 2 + (y x - y p) ^ 2) := by
    intro x p hp
    by_cases e : pg p = pg x
    · rw [hsame p x e, hp]; congr 1; ring
    · rw [hdiff p x e, hp]; congr 1; ring
  have ha := hr a
  have hb := hr b
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · have ea : r a = 0 := by linarith
    have eb : r b = 0 := by linarith
    refine ⟨a, ea, ?_⟩
    rw [h0 a a ea, ea]
    simp
  · obtain ⟨p, hp, hyp⟩ := hsp ((r b * y a + r a * y b) / (r a + r b))
    refine ⟨p, hp, ?_⟩
    rw [h0 a p hp, h0' b p hp, hdiff a b h, hyp]
    set D := (r a + r b) ^ 2 + (y a - y b) ^ 2
    have hne := hz.ne'
    have e1 : r a ^ 2 + (y a - (r b * y a + r a * y b) / (r a + r b)) ^ 2 =
        (r a / (r a + r b)) ^ 2 * D := by simp only [D]; field_simp; ring
    have e2 : r b ^ 2 + (y b - (r b * y a + r a * y b) / (r a + r b)) ^ 2 =
        (r b / (r a + r b)) ^ 2 * D := by simp only [D]; field_simp; ring
    rw [e1, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg ha hz.le), Real.sqrt_sq (div_nonneg hb hz.le), ← add_mul,
      ← add_div, div_self hne, one_mul]

/-- 貼り合わせ：`a c` の測地線上の点 `p` を足し、`{a,b,p}` と `{b,c,p}` を `{b,p}` で貼る。 -/
theorem glue (hd : ∀ a b : X, d a b ≤ shade pg r y {a, b}) (hsymm : ∀ a b : X, d a b = d b a)
    {a b c p : X} (hp : d a p + d p c ≤ d a c)
    (h1 : 2 * shade pg r y {a, b, p} ≤ d a b + d b p + d p a)
    (h2 : 2 * shade pg r y {b, c, p} ≤ d b c + d c p + d p b) :
    2 * shade pg r y {a, b, c} ≤ d a b + d b c + d c a := by
  have hsub : ({b, p} : Finset X) ⊆ {a, b, p} ∩ {b, c, p} := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hs := shade_submod (pg := pg) (r := r) (y := y) {a, b, p} {b, c, p} ⟨b, hsub (by simp)⟩
  have m1 := shade_mono (pg := pg) (r := r) (y := y) _ _ hsub
  have m2 := shade_mono (pg := pg) (r := r) (y := y) {a, b, c} ({a, b, p} ∪ {b, c, p}) (by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto)
  have := hd b p
  have := hsymm a p
  have := hsymm c p
  have := hsymm p b
  have := hsymm c a
  linarith

/-- 3 点の上界（重なっていてもよい）。 -/
theorem shade_three (hr : ∀ x, 0 ≤ r x) (hsp : ∀ s : ℝ, ∃ p, r p = 0 ∧ y p = s)
    (hsame : ∀ a b, pg a = pg b → d a b = √((r a - r b) ^ 2 + (y a - y b) ^ 2))
    (hdiff : ∀ a b, pg a ≠ pg b → d a b = √((r a + r b) ^ 2 + (y a - y b) ^ 2))
    (hsymm : ∀ a b : X, d a b = d b a) (a b c : X) :
    2 * shade pg r y {a, b, c} ≤ d a b + d b c + d c a := by
  have hd := shade_pair_ge hsame hdiff
  -- 背の点を含む 3 点
  have hspine : ∀ a c p : X, r p = 0 →
      2 * shade pg r y {a, p, c} ≤ d a p + d p c + d c a := by
    intro a c p hp
    by_cases h : pg a = pg c
    · refine shade_page (i := pg a) hsame hdiff fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hp
      · exact Or.inl h.symm
    · obtain ⟨q, hq, hle⟩ := crossing hr hsp hsame hdiff h
      refine glue hd hsymm hle (shade_page (i := pg a) hsame hdiff fun x hx => ?_)
        (shade_page (i := pg c) hsame hdiff fun x hx => ?_)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hp
        · exact Or.inr hq
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inr hp
        · exact Or.inl rfl
        · exact Or.inr hq
  -- `a, c` が違うページにある 3 点
  have hsplit : ∀ a b c : X, pg a ≠ pg c →
      2 * shade pg r y {a, b, c} ≤ d a b + d b c + d c a := by
    intro a b c h
    obtain ⟨p, hp, hle⟩ := crossing hr hsp hsame hdiff h
    refine glue hd hsymm hle ?_ ?_
    · have := hspine a b p hp
      rw [show ({a, b, p} : Finset X) = {a, p, b} by ext x; simp; tauto]
      linarith [hsymm a b, hsymm b p, hsymm p a]
    · have := hspine b c p hp
      rw [show ({b, c, p} : Finset X) = {b, p, c} by ext x; simp; tauto]
      linarith [hsymm b c, hsymm c p, hsymm p b]
  by_cases h1 : pg a = pg c
  · by_cases h2 : pg a = pg b
    · refine shade_page (i := pg a) hsame hdiff fun x hx => Or.inl ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact h2.symm
      · exact h1.symm
    · have := hsplit a c b h2
      rw [show ({a, b, c} : Finset X) = {a, c, b} by ext x; simp; tauto]
      linarith [hsymm a b, hsymm b c, hsymm c a]
  · exact hsplit a b c h1

/-- 核：（ページ、背からの距離、高さ）の座標を持ち、背の点を全部含む空間の上で `shade` は `Shared`。
ページの枚数は任意の有限。 -/
theorem shared_shade (hr : ∀ x, 0 ≤ r x) (hsp : ∀ s : ℝ, ∃ p, r p = 0 ∧ y p = s)
    (hsame : ∀ a b, pg a = pg b → d a b = √((r a - r b) ^ 2 + (y a - y b) ^ 2))
    (hdiff : ∀ a b, pg a ≠ pg b → d a b = √((r a + r b) ^ 2 + (y a - y b) ^ 2)) :
    Shared d (shade pg r y) := by
  have hsymm : ∀ a b : X, d a b = d b a := by
    intro a b
    by_cases h : pg a = pg b
    · rw [hsame a b h, hsame b a h.symm]; congr 1; ring
    · rw [hdiff a b h, hdiff b a (Ne.symm h)]; congr 1; ring
  have h3 := shade_three hr hsp hsame hdiff hsymm
  refine ⟨shade_mono, shade_submod, fun a b _ => ?_, fun a b z _ _ _ => h3 a b z, hsymm⟩
  refine le_antisymm ?_ (shade_pair_ge hsame hdiff a b)
  have h := h3 a b b
  have hbb : d b b = 0 := by rw [hsame b b rfl]; simp
  rw [show ({a, b, b} : Finset X) = {a, b} by simp, hbb, hsymm b a] at h
  linarith

end Assemble

end Core

/-! ## 星型の木（写し） -/

section Star

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 写し（元：OmegaBook.lean の `Star`）。 -/
abbrev Star (ι : Type) [Fintype ι] : Type :=
  {v : PiLp 1 (fun _ : ι => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 写し（元：OmegaBook.lean の `pt`）。 -/
def pt (i : ι) (a : ℝ) (ha : 0 ≤ a) : Star ι :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し（元：OmegaBook.lean の `exists_pt`）。 -/
theorem exists_pt (x : Star ι) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 写し（元：OmegaBook.lean の `dist_pt`）。 -/
theorem dist_pt (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  have key : ∀ k : ι, dist ((pt i a ha).1 k) ((pt j b hb).1 k) =
      if i = j then (if k = i then |a - b| else 0)
      else (if k = i then a else 0) + (if k = j then b else 0) := by
    intro k
    change dist (if k = i then a else 0) (if k = j then b else 0) = _
    rw [Real.dist_eq]
    by_cases hij : i = j
    · subst hij
      by_cases hk : k = i <;> simp [hk]
    · by_cases hk : k = i
      · subst hk; simp [hij, abs_of_nonneg ha]
      · by_cases hk' : k = j
        · subst hk'; simp [hij, hk, abs_of_nonneg hb]
        · simp [hij, hk, hk']
  rw [Finset.sum_congr rfl fun k _ => key k]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Finset.sum_add_distrib]

/-- 写し（元：OmegaBook.lean の `prod_dist_sq`）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- 星と直線の積の上で、座標（ページ・半径）を与える関数があれば `shade` は `Shared`。 -/
theorem shared_of_coord [Nonempty ι] [DecidableEq (WithLp 2 (Star ι × ℝ))] (pg : Star ι → ι)
    (r : Star ι → ℝ) (hr : ∀ x, 0 ≤ r x) (hx : ∀ x, x = pt (pg x) (r x) (hr x)) :
    Shared (fun a b : WithLp 2 (Star ι × ℝ) => dist a b)
      (shade (fun x => pg x.fst) (fun x => r x.fst) fun x => x.snd) := by
  have hd : ∀ a b : WithLp 2 (Star ι × ℝ), dist a b =
      √((if pg a.fst = pg b.fst then |r a.fst - r b.fst| else r a.fst + r b.fst) ^ 2
        + (a.snd - b.snd) ^ 2) := by
    intro a b
    have e : dist a.fst b.fst =
        if pg a.fst = pg b.fst then |r a.fst - r b.fst| else r a.fst + r b.fst := by
      conv_lhs => rw [hx a.fst, hx b.fst]
      exact dist_pt _ _ _ _ _ _
    rw [← Real.sqrt_sq (dist_nonneg (x := a) (y := b)), prod_dist_sq, e, Real.dist_eq, sq_abs]
  refine shared_shade (fun x => hr _) (fun s => ?_) (fun a b h => ?_) fun a b h => ?_
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨WithLp.toLp 2 (pt i 0 le_rfl, s), ?_, rfl⟩
    have h1 := dist_pt (pg (pt i 0 le_rfl)) i (r (pt i 0 le_rfl)) 0 (hr _) le_rfl
    rw [← hx, dist_self] at h1
    have h2 := hr (pt i 0 le_rfl)
    change r (pt i 0 le_rfl) = 0
    split_ifs at h1
    · rw [sub_zero, abs_of_nonneg h2] at h1; exact h1.symm
    · linarith
  · rw [hd, if_pos h, sq_abs]
  · rw [hd, if_neg h]

/-- 足の本数が任意（1 本以上・有限）の星と直線の ℓ2 積の上にも `Shared` な値段がある。 -/
theorem exists_shared_star_line [Nonempty ι] [DecidableEq (WithLp 2 (Star ι × ℝ))] :
    ∃ δ : Finset (WithLp 2 (Star ι × ℝ)) → ℝ,
      Shared (fun a b : WithLp 2 (Star ι × ℝ) => dist a b) δ := by
  choose pg r hr hx using exists_pt (ι := ι)
  exact ⟨_, shared_of_coord pg r hr hx⟩

end Star

/-! ## 本 -/

/-- 写し（元：OmegaBook.lean の `Book`）。足 3 本の星型の木と直線の ℓ2 積。 -/
abbrev Book : Type := WithLp 2 (Star (Fin 3) × ℝ)

/-- 写し（元：OmegaBook.lean の `tip`）。`h ≥ 0` では半径 `h`。 -/
noncomputable def tip (h : ℝ) (i : Fin 3) : Book :=
  WithLp.toLp 2 (pt i (max h 0) (le_max_right _ _), 0)

/-- 星の点の足の番号（中心は 0 番に入れる）。 -/
noncomputable def leg (x : Star (Fin 3)) : Fin 3 :=
  if 0 < x.1 1 then 1 else if 0 < x.1 2 then 2 else 0

/-- 星の点の中心からの距離。 -/
noncomputable def rad (x : Star (Fin 3)) : ℝ := x.1 (leg x)

theorem leg_pt (i : Fin 3) {a : ℝ} (ha : 0 < a) : leg (pt i a ha.le) = i := by
  fin_cases i <;> simp [leg, pt, ha]

theorem rad_pt (i : Fin 3) {a : ℝ} (ha : 0 < a) : rad (pt i a ha.le) = a := by
  rw [rad, leg_pt i ha]; simp [pt]

theorem pt_zero (i j : Fin 3) : pt i 0 le_rfl = pt j 0 le_rfl := by
  apply Subtype.ext; ext k; simp [pt]

theorem leg_rad (x : Star (Fin 3)) : ∃ h : 0 ≤ rad x, x = pt (leg x) (rad x) h := by
  obtain ⟨i, a, ha, rfl⟩ := exists_pt x
  rcases ha.eq_or_lt with rfl | hpos
  · have e : rad (pt i 0 le_rfl) = 0 := by simp [rad, pt]
    refine ⟨e.ge, ?_⟩
    simp only [e]
    exact pt_zero _ _
  · refine ⟨(rad_pt i hpos).ge.trans' hpos.le, ?_⟩
    simp only [rad_pt i hpos, leg_pt i hpos]

/-- 本の上の共有の値段。 -/
noncomputable def bookδ : Finset Book → ℝ :=
  shade (fun x : Book => leg x.fst) (fun x => rad x.fst) fun x => x.snd

/-- 主定理：本の全体の上で `bookδ` は `Shared`。 -/
theorem shared_book [DecidableEq Book] : Shared (fun a b : Book => dist a b) bookδ :=
  shared_of_coord leg rad (fun x => (leg_rad x).1) fun x => (leg_rad x).2

/-! ## 先端 3 点の値 -/

/-- 先端 3 点で上端を `v` にしたときの上半分の値段。 -/
theorem F_tips [DecidableEq Book] {h : ℝ} (hh : 0 < h) {y : Book → ℝ} (hy : ∀ i, y (tip h i) = 0)
    (v : ℝ) :
    F (fun x : Book => leg x.fst) (fun x => rad x.fst) y {tip h 0, tip h 1, tip h 2} v =
      (3 * √(h ^ 2 + v ^ 2) - v) / 2 := by
  have hl : ∀ i, leg (tip h i).fst = i := by
    intro i
    have e : (tip h i).fst = pt i h hh.le := by simp only [tip, max_eq_left hh.le]; rfl
    rw [e, leg_pt i hh]
  have hr : ∀ i, rad (tip h i).fst = h := by
    intro i
    have e : (tip h i).fst = pt i h hh.le := by simp only [tip, max_eq_left hh.le]; rfl
    rw [e, rad_pt i hh]
  have hE : ∀ i θ, (ex (fun x : Book => leg x.fst) (fun x => rad x.fst) y
      {tip h 0, tip h 1, tip h 2} v i θ : ℝ) =
        max (h * cos θ + -v * sin θ) (0 * cos θ + 0 * sin θ) := by
    intro i θ
    have hm : tip h i ∈ ({tip h 0, tip h 1, tip h 2} : Finset Book) := by
      fin_cases i <;> simp
    refine le_antisymm (ex_le (le_max_of_le_right (by simp)) fun x hx _ => ?_) (max_le ?_ ?_)
    · refine le_max_of_le_left ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rw [hr, hy, zero_sub]
    · have := le_ex (pg := fun x : Book => leg x.fst) (r := fun x => rad x.fst) (y := y) (v := v)
        (θ := θ) hm (hl i)
      simpa only [hr, hy, zero_sub] using this
    · simp
  unfold F
  simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [intervalIntegral.integral_const_mul, int_max]
  simp only [sub_zero, neg_sq, add_zero]
  push_cast
  ring

theorem G_tips [DecidableEq Book] {h : ℝ} (hh : 0 < h) {y : Book → ℝ}
    (hy : ∀ i, y (tip h i) = 0) :
    G (fun x : Book => leg x.fst) (fun x => rad x.fst) y {tip h 0, tip h 1, tip h 2} =
      √2 * h := by
  have ht0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine le_antisymm ?_ (le_ciInf fun v => ?_)
  · refine (ciInf_le (bdd ⟨tip h 0, by simp⟩) (h * √2 / 4)).trans ?_
    rw [F_tips hh hy, show h ^ 2 + (h * √2 / 4) ^ 2 = (3 * h * √2 / 4) ^ 2 by
      linear_combination (-(h ^ 2) / 2) * ht2, Real.sqrt_sq (by positivity)]
    linarith
  · rw [F_tips hh hy]
    have : (v + 2 * √2 * h) / 3 ≤ √(h ^ 2 + v ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (√2 * h - 4 * v)]
    linarith

/-- 上端の実現：先端 3 点の値は `2√2·h`（`OmegaBook.book_delta_le` の上界が等号で成り立つ）。 -/
theorem bookδ_tips [DecidableEq Book] {h : ℝ} (hh : 0 < h) :
    bookδ {tip h 0, tip h 1, tip h 2} = 2 * √2 * h := by
  unfold bookδ
  rw [shade_of_mem (x := tip h 0) (by simp), G_tips hh fun i => rfl,
    G_tips hh fun i => by simp [tip]]
  ring

/-- まとめ：本の上に、先端 3 点の値が `2√2·h` になる `Shared` な値段がある。 -/
theorem exists_shared_book [DecidableEq Book] :
    ∃ δ : Finset Book → ℝ, Shared (fun a b : Book => dist a b) δ ∧
      ∀ h : ℝ, 0 < h → δ {tip h 0, tip h 1, tip h 2} = 2 * √2 * h :=
  ⟨bookδ, shared_book, fun _ hh => bookδ_tips hh⟩

/-! ## 平面の上の `Shared` の一意性（写し）

この節（`PlaneCopy`）の宣言は全部 `SharedUnique.lean` の写し（元の名前のまま、証明ごと。使わないものは省いた）。 -/

namespace PlaneCopy

section Basic

variable {X : Type*} [DecidableEq X]

/-- 1 点を足したときの増分の上界（写し、元：`OmegaBound.lean`）。 -/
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

/-- 測地線の上の点は無料（記録 §2 の 1）。`z` が `a, b ∈ I` の「間」にあれば値段は変わらない。 -/
theorem between_free {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hz : z ∉ I)
    (hbet : d a z + d z b = d a b) : δ (insert z I) = δ I := by
  have h1 := copy_increment h ha hb hab hz
  have h2 := h.mono I (insert z I) (Finset.subset_insert z I)
  rw [hbet, sub_self, zero_div] at h1
  linarith

/-- `between_free` の、`z ∉ I` を外した形（`z ∈ I` なら自明）。 -/
theorem between_free' {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hbet : d a z + d z b = d a b) : δ (insert z I) = δ I := by
  by_cases hz : z ∈ I
  · rw [Finset.insert_eq_of_mem hz]
  · exact between_free h ha hb hab hz hbet

/-- 5 点の下界（記録 §4.1）。 -/
theorem five_point_lower {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ) {a b c x y : X}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y) (hbc : b ≠ c) (hbx : b ≠ x)
    (hby : b ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    d x y + (d a c + d b c - d a y - d c y - d b x - d c x) / 2 ≤ δ {a, b, c} := by
  -- (S2) を {a,c,x} と {a,c,y} に
  have i1 : ({a, c, x} : Finset X) ∩ {a, c, y} = {a, c} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst h1 <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have hs1 := h.submod {a, c, x} {a, c, y} ⟨a, by rw [i1]; simp⟩
  rw [i1, h.two a c hac] at hs1
  have hm1 : δ {x, y} ≤ δ (({a, c, x} : Finset X) ∪ {a, c, y}) :=
    h.mono _ _ (by intro w; simp only [Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union]; tauto)
  rw [h.two x y hxy] at hm1
  have t1 := h.three a c y hac hcy hay
  -- (S2) を {a,b,c} と {b,c,x} に
  have i2 : ({a, b, c} : Finset X) ∩ {b, c, x} = {b, c} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst h1 <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have hs2 := h.submod {a, b, c} {b, c, x} ⟨b, by rw [i2]; simp⟩
  rw [i2, h.two b c hbc] at hs2
  have hm2 : δ {a, c, x} ≤ δ (({a, b, c} : Finset X) ∪ {b, c, x}) :=
    h.mono _ _ (by intro w; simp only [Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union]; tauto)
  have t2 := h.three b c x hbc hcx hbx
  have s1 := h.symm y a
  have s2 := h.symm x b
  linarith

end Basic

/-! ## 写し（元：SharedWidth.lean）：直線の幅と平面の平均の幅 -/

/-- 直線の上の点集合の幅（写し、元：`SharedWidth.lean`）。 -/
noncomputable def width (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

section Width

variable {X : Type*}

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) :
    width (S.image f) = S.sup' hS f - S.inf' hS f := by
  rw [width, dif_pos (hS.image f), Finset.max'_eq_sup', Finset.min'_eq_inf',
    Finset.sup'_image, Finset.inf'_image]
  rfl

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image_empty (f : X → ℝ) : width ((∅ : Finset X).image f) = 0 := by
  simp [width]

variable [DecidableEq X]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image_pair (f : X → ℝ) (a b : X) :
    width (({a, b} : Finset X).image f) = |f a - f b| := by
  rw [width_image f _ ⟨a, by simp⟩]
  simp [Finset.sup'_insert, Finset.inf'_insert, max_sub_min_eq_abs, abs_sub_comm]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image_triple (f : X → ℝ) (a b z : X) :
    2 * width (({a, b, z} : Finset X).image f) = |f a - f b| + |f b - f z| + |f z - f a| := by
  rw [width_image f _ (Finset.insert_nonempty _ _)]
  simp only [Finset.insert_nonempty, Finset.singleton_nonempty, Finset.sup'_insert,
    Finset.inf'_insert, Finset.sup'_singleton, Finset.inf'_singleton]
  generalize f a = p, f b = q, f z = r
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3,
      sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;> linarith

/-- 直線の幅の引き戻しは `Shared`（写し、元：`SharedWidth.lean`）。 -/
theorem shared_width_pullback (f : X → ℝ) :
    Shared (fun a b => |f a - f b|) (fun S => width (S.image f)) where
  mono := by
    intro S T h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [width_image_empty]
      rcases T.eq_empty_or_nonempty with rfl | hT
      · rw [width_image_empty]
      · rw [width_image f T hT]
        obtain ⟨x, hx⟩ := hT
        have := T.le_sup' f hx
        have := T.inf'_le f hx
        linarith
    · rw [width_image f S hS, width_image f T (hS.mono h)]
      have := Finset.sup'_mono f h hS
      have := Finset.inf'_mono f h hS
      linarith
  submod := by
    intro A B h
    have hA := h.mono Finset.inter_subset_left
    have hB := h.mono Finset.inter_subset_right
    rw [width_image f _ h, width_image f _ hA, width_image f _ hB,
      width_image f _ (hA.mono Finset.subset_union_left), Finset.sup'_union hA hB,
      Finset.inf'_union hA hB]
    have := Finset.sup'_mono f Finset.inter_subset_left h
    have := Finset.sup'_mono f Finset.inter_subset_right h
    have := Finset.inf'_mono f Finset.inter_subset_left h
    have := Finset.inf'_mono f Finset.inter_subset_right h
    have := max_add_min (A.sup' hA f) (B.sup' hB f)
    have := max_add_min (A.inf' hA f) (B.inf' hB f)
    have := le_min ‹(A ∩ B).sup' h f ≤ A.sup' hA f› ‹(A ∩ B).sup' h f ≤ B.sup' hB f›
    have := max_le ‹A.inf' hA f ≤ (A ∩ B).inf' h f› ‹B.inf' hB f ≤ (A ∩ B).inf' h f›
    linarith
  two := fun a b _ => width_image_pair f a b
  three := fun a b z _ _ _ => (width_image_triple f a b z).le
  symm := fun a b => abs_sub_comm _ _

end Width

/-- Euclid 平面（写し、元：`SharedWidth.lean`）。 -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- 角度 `θ` の単位ベクトル（写し、元：`SharedWidth.lean`）。 -/
noncomputable def e (θ : ℝ) : P := !₂[Real.cos θ, Real.sin θ]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem inner_e (θ : ℝ) (v : P) : inner ℝ (e θ) v = Real.cos θ * v 0 + Real.sin θ * v 1 := by
  simp [e, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- 平均の幅（写し、元：`SharedWidth.lean`）。 -/
noncomputable def meanWidth (S : Finset P) : ℝ :=
  (1 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi), width (S.image fun x => inner ℝ (e θ) x)

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem continuous_inner_e (v : P) : Continuous fun θ => (inner ℝ (e θ) v : ℝ) := by
  simp only [inner_e]
  fun_prop

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem continuous_width (S : Finset P) :
    Continuous fun θ => width (S.image fun x => inner ℝ (e θ) x) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [width_image_empty]
    exact continuous_const
  · simp only [width_image _ S hS]
    exact (Continuous.finset_sup'_apply hS fun x _ => continuous_inner_e x).sub
      (Continuous.finset_inf'_apply hS fun x _ => continuous_inner_e x)

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem periodic_abs_cos : Function.Periodic (fun θ => |Real.cos θ|) (2 * Real.pi) := by
  intro θ
  simp only [Real.cos_add_two_pi]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem integral_abs_cos (t : ℝ) : ∫ θ in t..(t + 2 * Real.pi), |Real.cos θ| = 4 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun θ => |Real.cos θ| := Real.continuous_cos.abs
  rw [periodic_abs_cos.intervalIntegral_add_eq t (-(Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.cos)]
    · rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun θ => -Real.cos θ)]
    · have h3 : Real.sin (-(Real.pi / 2) + 2 * Real.pi) = -1 := by
        rw [Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      rw [intervalIntegral.integral_neg, integral_cos, h3, Real.sin_pi_div_two]; norm_num
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  rw [h1, h2]; norm_num

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem integral_abs_inner (v : P) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (e θ) v| = 4 * ‖v‖ := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hn : ‖z‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [hz, Fin.sum_univ_two]
  have h0 : ‖v‖ * Real.cos z.arg = v 0 := by rw [← hn, Complex.norm_mul_cos_arg]
  have h1 : ‖v‖ * Real.sin z.arg = v 1 := by rw [← hn, Complex.norm_mul_sin_arg]
  have h : ∀ θ, |inner ℝ (e θ) v| = ‖v‖ * |Real.cos (θ - z.arg)| := by
    intro θ
    rw [inner_e, ← abs_of_nonneg (norm_nonneg v), ← abs_mul,
      Real.cos_sub]
    congr 1
    linear_combination (-Real.cos θ) * h0 - Real.sin θ * h1
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|),
    show 2 * Real.pi - z.arg = (0 - z.arg) + 2 * Real.pi by ring, integral_abs_cos]
  ring

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem integral_abs_sub (a b : P) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (e θ) a - inner ℝ (e θ) b| = 4 * dist a b := by
  simp only [← inner_sub_right]
  rw [integral_abs_inner, dist_eq_norm]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem intervalIntegrable_abs_sub (a b : P) :
    IntervalIntegrable (fun θ => |(inner ℝ (e θ) a : ℝ) - inner ℝ (e θ) b|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((continuous_inner_e a).sub (continuous_inner_e b)).abs.intervalIntegrable _ _

section Plane

variable [DecidableEq P]

/-- 2 点の平均の幅は距離（写し、元：`SharedWidth.lean`）。 -/
theorem meanWidth_pair (a b : P) : meanWidth {a, b} = dist a b := by
  unfold meanWidth
  simp only [width_image_pair]
  rw [integral_abs_sub]
  ring

/-- 3 点の平均の幅の 2 倍は周長（写し、元：`SharedWidth.lean`）。 -/
theorem meanWidth_triangle (a b c : P) :
    2 * meanWidth {a, b, c} = dist a b + dist b c + dist c a := by
  have h : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * width (({a, b, c} : Finset P).image fun x => inner ℝ (e θ) x)
        = 4 * dist a b + 4 * dist b c + 4 * dist c a := by
    simp only [width_image_triple]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_abs_sub a b).add (intervalIntegrable_abs_sub b c))
        (intervalIntegrable_abs_sub c a),
      intervalIntegral.integral_add (intervalIntegrable_abs_sub a b)
        (intervalIntegrable_abs_sub b c),
      integral_abs_sub, integral_abs_sub, integral_abs_sub]
  rw [intervalIntegral.integral_const_mul] at h
  unfold meanWidth
  linarith

/-- 平面の距離と平均の幅は `Shared`（写し、元：`SharedWidth.lean`）。 -/
theorem shared_meanWidth : Shared (fun a b : P => dist a b) meanWidth where
  mono := by
    intro S T h
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact intervalIntegral.integral_mono_on (by positivity)
      ((continuous_width S).intervalIntegrable _ _) ((continuous_width T).intervalIntegrable _ _)
      fun θ _ => (shared_width_pullback fun x : P => inner ℝ (e θ) x).mono S T h
  submod := by
    intro A B h
    have hi := fun S => (continuous_width S).intervalIntegrable (μ := MeasureTheory.volume)
      0 (2 * Real.pi)
    have := intervalIntegral.integral_mono_on (by positivity)
      ((hi (A ∪ B)).add (hi (A ∩ B))) ((hi A).add (hi B))
      fun θ _ => (shared_width_pullback fun x : P => inner ℝ (e θ) x).submod A B h
    rw [intervalIntegral.integral_add (hi _) (hi _),
      intervalIntegral.integral_add (hi _) (hi _)] at this
    unfold meanWidth
    linarith
  two := fun a b _ => meanWidth_pair a b
  three := fun a b z _ _ _ => (meanWidth_triangle a b z).le
  symm := fun a b => dist_comm a b

/-! ## 平面の上の `Shared` -/

omit [DecidableEq P] in
/-- 直線から遠い点への距離の評価（`triangle_lower` の補題）。`t` が十分大きければ
`‖v‖·‖w − t•v‖ ≤ t‖v‖² − ⟪w, v⟫ + η‖v‖`。 -/
theorem norm_sub_smul_le (w v : P) {η t : ℝ} (hη : 0 < η)
    (ht : 2 * η * ‖w‖ * ‖v‖ + ‖v‖ * ‖w‖ ^ 2 ≤ 2 * η * (t * ‖v‖ ^ 2)) :
    ‖v‖ * ‖w - t • v‖ ≤ t * ‖v‖ ^ 2 - inner ℝ w v + η * ‖v‖ := by
  have hL := norm_nonneg v
  have hW := norm_nonneg w
  have hsq : ‖w - t • v‖ ^ 2 = ‖w‖ ^ 2 - 2 * t * inner ℝ w v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hq := abs_le.mp (abs_real_inner_le_norm w v)
  set q := inner ℝ w v
  have hA : ‖v‖ * ‖w‖ ^ 2 ≤ 2 * η * (t * ‖v‖ ^ 2 - q) := by nlinarith
  have hA0 : 0 ≤ t * ‖v‖ ^ 2 - q := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_nonneg hL (sq_nonneg ‖w‖)]
  have hR : 0 ≤ t * ‖v‖ ^ 2 - q + η * ‖v‖ := by nlinarith
  apply le_of_pow_le_pow_left₀ two_ne_zero hR
  rw [mul_pow, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hA hL, sq_nonneg q, sq_nonneg (η * ‖v‖)]

/-- 平面の相異なる 3 点で、周長 ≤ `2δ`（記録 §4.1 の系：`x, y` を直線 `ab` の上で遠ざける）。 -/
theorem triangle_lower {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {a b c : P} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dist a b + dist b c + dist c a ≤ 2 * δ {a, b, c} := by
  set v := b - a with hvdef
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hL : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set K := ‖c - a‖ + ‖c - b‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set t := (K + K ^ 2 / (2 * η)) / ‖v‖ with htdef
  have htL : t * ‖v‖ = K + K ^ 2 / (2 * η) := by
    rw [htdef]; field_simp
  have hKt : K ≤ t * ‖v‖ := by rw [htL]; have : 0 ≤ K ^ 2 / (2 * η) := by positivity
                               linarith
  have ht0 : 0 < t := by rw [htdef]; positivity
  have key : 2 * η * (t * ‖v‖ ^ 2) = ‖v‖ * (2 * η * K + K ^ 2) := by
    rw [show t * ‖v‖ ^ 2 = (t * ‖v‖) * ‖v‖ by ring, htL]
    field_simp
  set x := b + t • v with hx
  set y := a - t • v with hy
  -- 距離
  have dab : dist a b = ‖v‖ := by rw [dist_eq_norm, norm_sub_rev]
  have exy : x - y = (1 + 2 * t) • v := by rw [hx, hy, hvdef]; module
  have dxy : dist x y = (1 + 2 * t) * ‖v‖ := by
    rw [dist_eq_norm, exy, norm_smul, Real.norm_of_nonneg (by linarith)]
  have eay : a - y = t • v := by rw [hy]; abel
  have day : dist a y = t * ‖v‖ := by
    rw [dist_eq_norm, eay, norm_smul, Real.norm_of_nonneg ht0.le]
  have ebx : b - x = -(t • v) := by rw [hx]; abel
  have dbx : dist b x = t * ‖v‖ := by
    rw [dist_eq_norm, ebx, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
  have eax : a - x = -((1 + t) • v) := by rw [hx, hvdef]; module
  have dax : dist a x = (1 + t) * ‖v‖ := by
    rw [dist_eq_norm, eax, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have eby : b - y = (1 + t) • v := by rw [hy, hvdef]; module
  have dby : dist b y = (1 + t) * ‖v‖ := by
    rw [dist_eq_norm, eby, norm_smul, Real.norm_of_nonneg (by linarith)]
  have ecx : c - x = (c - b) - t • v := by rw [hx]; abel
  have ecy : c - y = (c - a) - t • (-v) := by rw [hy, smul_neg]; abel
  -- 遠い点の評価
  have hcb := norm_nonneg (c - b)
  have hca := norm_nonneg (c - a)
  have hcbK : ‖c - b‖ ≤ K := by linarith
  have hcaK : ‖c - a‖ ≤ K := by linarith
  have hKsq : ∀ s : ℝ, 0 ≤ s → s ≤ K →
      2 * η * s * ‖v‖ + ‖v‖ * s ^ 2 ≤ ‖v‖ * (2 * η * K + K ^ 2) := by
    intro s hs0 hsK
    have h1 := mul_le_mul_of_nonneg_left hsK (by positivity : 0 ≤ 2 * η)
    have h2 := pow_le_pow_left₀ hs0 hsK 2
    have h3 : 2 * η * s + s ^ 2 ≤ 2 * η * K + K ^ 2 := add_le_add h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 hL.le
    linarith
  have bx := norm_sub_smul_le (c - b) v (t := t) hη0 (by rw [key]; exact hKsq _ hcb hcbK)
  have by' := norm_sub_smul_le (c - a) (-v) (t := t) hη0
    (by rw [norm_neg, key]; exact hKsq _ hca hcaK)
  rw [norm_neg, inner_neg_right, ← ecy] at by'
  rw [← ecx] at bx
  have hin : inner ℝ (c - a) v - inner ℝ (c - b) v = ‖v‖ ^ 2 := by
    rw [← inner_sub_left, show c - a - (c - b) = v by rw [hvdef]; abel,
      real_inner_self_eq_norm_sq]
  have hsum : ‖c - x‖ + ‖c - y‖ ≤ (1 + 2 * t) * ‖v‖ + 2 * η := by
    have : ‖v‖ * (‖c - x‖ + ‖c - y‖) ≤ ‖v‖ * ((1 + 2 * t) * ‖v‖ + 2 * η) := by
      have e1 : ‖v‖ * (‖c - x‖ + ‖c - y‖) = ‖v‖ * ‖c - x‖ + ‖v‖ * ‖c - y‖ := by ring
      have e2 : ‖v‖ * ((1 + 2 * t) * ‖v‖ + 2 * η)
          = (t * ‖v‖ ^ 2 - inner ℝ (c - b) v + η * ‖v‖)
            + (t * ‖v‖ ^ 2 - -inner ℝ (c - a) v + η * ‖v‖) := by
        linear_combination (-1 : ℝ) * hin
      rw [e1, e2]
      exact add_le_add bx by'
    exact le_of_mul_le_mul_left this hL
  -- 相異なること
  have hcx : c ≠ x := by
    intro hc
    have h1 := norm_sub_norm_le (t • v) (c - b)
    rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev (t • v) (c - b), ← ecx,
      sub_eq_zero.mpr hc, norm_zero] at h1
    linarith
  have hcy : c ≠ y := by
    intro hc
    have h1 := norm_sub_norm_le (t • -v) (c - a)
    rw [norm_sub_rev (t • -v) (c - a), ← ecy, sub_eq_zero.mpr hc, norm_zero, norm_smul,
      Real.norm_of_nonneg ht0.le, norm_neg] at h1
    linarith
  have p1 : 0 < (1 + t) * ‖v‖ := mul_pos (by linarith) hL
  have p2 : 0 < t * ‖v‖ := mul_pos ht0 hL
  have p3 : 0 < (1 + 2 * t) * ‖v‖ := mul_pos (by linarith) hL
  have hax : a ≠ x := fun e' => by rw [e', dist_self] at dax; linarith
  have hay : a ≠ y := fun e' => by rw [e', dist_self] at day; linarith
  have hbx : b ≠ x := fun e' => by rw [e', dist_self] at dbx; linarith
  have hby : b ≠ y := fun e' => by rw [e', dist_self] at dby; linarith
  have hxy : x ≠ y := fun e' => by rw [e', dist_self] at dxy; linarith
  have h5 := five_point_lower h hab hac hax hay hbc hbx hby hcx hcy hxy
  try simp only at h5
  rw [dxy, day, dbx, dist_eq_norm c y, dist_eq_norm c x] at h5
  rw [dab, dist_comm c a]
  linarith

/-- 平面の 3 点（全部が一致する場合を除く）で `2δ = 周長`（記録 §4.1 の系＋(S4)）。
3 点が一直線でも、2 点が重なってもよい。3 点とも一致する場合は `δ` の 1 点の値が
`Shared` から決まらないので除く。 -/
theorem triangle_delta_eq {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    (a b c : P) (hne : ¬ (a = b ∧ b = c)) :
    2 * δ {a, b, c} = dist a b + dist b c + dist c a := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := fun e' => hne ⟨rfl, e'⟩
    have e' : ({a, a, c} : Finset P) = {a, c} := by ext; simp
    have := h.two a c hac
    try simp only at this
    rw [e', this, dist_self, dist_comm c a]
    ring
  by_cases hbc : b = c
  · subst hbc
    have e' : ({a, b, b} : Finset P) = {a, b} := by ext; simp
    have := h.two a b hab
    try simp only at this
    rw [e', this, dist_self, dist_comm b a]
    ring
  by_cases hac : a = c
  · subst hac
    have e' : ({a, b, a} : Finset P) = {a, b} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := h.two a b hab
    try simp only at this
    rw [e', this, dist_self, dist_comm b a]
    ring
  exact le_antisymm (h.three a b c hab hbc hac) (triangle_lower h hab hbc hac)

/-- 凸包の点は無料（記録 §2 の 4・§4.3 の (S6)）。`T ⊆ I` が空でなく、`q` が `T` の凸包の点なら
`δ (insert q I) = δ I`。 -/
theorem hull_free {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ) (I : Finset P) :
    ∀ T : Finset P, T.Nonempty → T ⊆ I → ∀ q ∈ convexHull ℝ (T : Set P),
      δ (insert q I) = δ I := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hT; exact absurd hT (by simp)
  | insert p T' hpT ih =>
    intro _ hsub q hq
    have hpI : p ∈ I := hsub (Finset.mem_insert_self p T')
    rcases T'.eq_empty_or_nonempty with hT' | hT'
    · subst hT'
      simp only [insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hq
      rw [hq, Finset.insert_eq_of_mem hpI]
    · rw [Finset.coe_insert, convexHull_insert (by simpa using hT')] at hq
      obtain ⟨p', hp', q', hq', hseg⟩ := (mem_convexJoin).mp hq
      rw [Set.mem_singleton_iff] at hp'
      subst hp'
      have hih := ih hT' ((Finset.subset_insert p' T').trans hsub) q' hq'
      have hle1 := h.mono I (insert q I) (Finset.subset_insert q I)
      by_cases hqm : q ∈ insert q' I
      · have := h.mono (insert q I) (insert q' I)
          (Finset.insert_subset hqm (Finset.subset_insert q' I))
        linarith
      · have hpq' : p' ≠ q' := by
          intro e'
          subst e'
          rw [segment_same, Set.mem_singleton_iff] at hseg
          exact hqm (by rw [hseg]; exact Finset.mem_insert_of_mem hpI)
        have hbf := between_free h (I := insert q' I) (a := p') (b := q') (z := q)
          (Finset.mem_insert_of_mem hpI) (Finset.mem_insert_self q' I) hpq' hqm
          (dist_add_dist_of_mem_segment hseg)
        have := h.mono (insert q I) (insert q (insert q' I))
          (Finset.insert_subset_insert q (Finset.subset_insert q' I))
        linarith

/-- 凸包の点を何個足しても値段は変わらない：`T ⊆ S ⊆ conv T`（`T` 空でない）なら `δ S = δ T`。 -/
theorem hull_free_set {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S T : Finset P} (hT : T.Nonempty) (hTS : T ⊆ S)
    (hS : (S : Set P) ⊆ convexHull ℝ (T : Set P)) : δ S = δ T := by
  have key : ∀ U : Finset P, (U : Set P) ⊆ convexHull ℝ (T : Set P) → δ (U ∪ T) = δ T := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert q U _ ih =>
      intro hU
      rw [Finset.coe_insert, Set.insert_subset_iff] at hU
      rw [Finset.insert_union, hull_free h (U ∪ T) T hT Finset.subset_union_right q hU.1,
        ih hU.2]
  have := key S hS
  rwa [Finset.union_eq_left.mpr hTS] at this

/-- 定理 C の、凸包が三角形（退化して線分でもよい）の場合：`a, b, c ∈ S ⊆ conv {a, b, c}`
（3 点とも一致はしない）なら `δ S = meanWidth S`。三角形とその内部の点、線分とその上の点を含む。 -/
theorem shared_plane_unique_triangle {δ : Finset P → ℝ}
    (h : Shared (fun a b : P => dist a b) δ) {S : Finset P} {a b c : P}
    (hne : ¬ (a = b ∧ b = c)) (hsub : ({a, b, c} : Finset P) ⊆ S)
    (hS : (S : Set P) ⊆ convexHull ℝ (({a, b, c} : Finset P) : Set P)) :
    δ S = meanWidth S := by
  rw [hull_free_set h ⟨a, by simp⟩ hsub hS,
    hull_free_set shared_meanWidth ⟨a, by simp⟩ hsub hS]
  have h1 := triangle_delta_eq h a b c hne
  have h2 := triangle_delta_eq shared_meanWidth a b c hne
  linarith

end Plane

section PlaneUnique

variable [DecidableEq P]

/-! ## 一般の有限集合（定理 C）

凸多角形の巡回順は使わない。超過 `δ S - meanWidth S` を考え、
* `excess_cut`：`A ∩ B` の凸包で `A` と `B` が仕切られていれば、超過は劣加法的。
* `excess_insert`：2 点以上の集合に点を足しても超過は増えない（どんな点でもよい）。

2 点から始めて点を足せば超過 ≤ 0、大きな三角形（超過 0）まで点を足せば超過 ≥ 0。 -/

omit [DecidableEq P] in
/-- 線分 `[u, v]` の上の点での一次関数の値は、両端の値の小さい方以上。 -/
theorem min_le_of_mem_segment {f : P → ℝ} (hf : IsLinearMap ℝ f) {u v c : P}
    (hc : c ∈ segment ℝ u v) : min (f u) (f v) ≤ f c :=
  (convex_halfSpace_ge hf (min (f u) (f v))).segment_subset
    (Set.mem_setOf_eq ▸ min_le_left (f u) (f v)) (Set.mem_setOf_eq ▸ min_le_right (f u) (f v)) hc

/-- 仕切りの条件のもとで、最大値は `A, B` について優加法的（等号の側）。 -/
theorem sup_cut {f : P → ℝ} (hf : IsLinearMap ℝ f) {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hU : (A ∪ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    A.sup' hA f + B.sup' hB f ≤ (A ∪ B).sup' hU f + (A ∩ B).sup' hC f := by
  obtain ⟨u, hu, eu⟩ := Finset.exists_mem_eq_sup' hA f
  obtain ⟨v, hv, ev⟩ := Finset.exists_mem_eq_sup' hB f
  obtain ⟨c, hc1, hc2⟩ := H u hu v hv
  have h1 := min_le_of_mem_segment hf hc1
  have h2 : f c ≤ (A ∩ B).sup' hC f :=
    convexHull_min (fun x hx => Finset.le_sup' f (Finset.mem_coe.mp hx))
      (convex_halfSpace_le hf ((A ∩ B).sup' hC f)) hc2
  have h3 : max (f u) (f v) ≤ (A ∪ B).sup' hU f :=
    max_le (Finset.le_sup' f (Finset.mem_union_left _ hu))
      (Finset.le_sup' f (Finset.mem_union_right _ hv))
  rw [eu, ev, ← max_add_min (f u) (f v)]
  exact add_le_add h3 (h1.trans h2)

/-- `sup_cut` の幅の形。 -/
theorem width_cut {f : P → ℝ} (hf : IsLinearMap ℝ f) {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    width (A.image f) + width (B.image f) ≤ width ((A ∪ B).image f) + width ((A ∩ B).image f) := by
  have hA := hC.mono Finset.inter_subset_left
  have hB := hC.mono Finset.inter_subset_right
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hg : IsLinearMap ℝ fun x => -f x :=
    ⟨fun x y => by rw [hf.map_add]; ring, fun c x => by rw [hf.map_smul]; simp⟩
  have neg : ∀ (S : Finset P) (hS : S.Nonempty), S.sup' hS (fun x => -f x) = -S.inf' hS f := by
    intro S hS
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x hx => neg_le_neg (Finset.inf'_le f hx)
    · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_inf' hS f
      rw [ex]
      exact Finset.le_sup' (fun x => -f x) hx
  have h1 := sup_cut hf hC hA hB hU H
  have h2 := sup_cut hg hC hA hB hU H
  rw [neg, neg, neg, neg] at h2
  rw [width_image f _ hA, width_image f _ hB, width_image f _ hU, width_image f _ hC]
  linarith

/-- `A` の点と `B` の点を結ぶ線分がいつも `conv (A ∩ B)` に当たるなら、平均の幅の劣モジュラ性は
等号（ここでは逆向きの不等式だけを述べる）。 -/
theorem meanWidth_cut {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    meanWidth A + meanWidth B ≤ meanWidth (A ∪ B) + meanWidth (A ∩ B) := by
  have hi := fun S => (continuous_width S).intervalIntegrable (μ := MeasureTheory.volume)
    0 (2 * Real.pi)
  have := intervalIntegral.integral_mono_on (by positivity)
    ((hi A).add (hi B)) ((hi (A ∪ B)).add (hi (A ∩ B)))
    fun θ _ => width_cut (f := fun x : P => inner ℝ (e θ) x)
      ⟨fun x y => inner_add_right _ _ _, fun c x => by simp [inner_smul_right]⟩ hC H
  rw [intervalIntegral.integral_add (hi _) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at this
  unfold meanWidth
  linarith

/-- 超過 `δ - meanWidth` は、仕切りの条件のもとで劣加法的。 -/
theorem excess_cut {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    (δ (A ∪ B) - meanWidth (A ∪ B)) + (δ (A ∩ B) - meanWidth (A ∩ B))
      ≤ (δ A - meanWidth A) + (δ B - meanWidth B) := by
  have h1 := h.submod A B hC
  have h2 := meanWidth_cut hC H
  linarith

/-- 一直線上の 2 点以上の有限集合では `δ = meanWidth`。 -/
theorem shared_plane_unique_line {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S : Finset P} (hS : (S : Set P).Nontrivial) (z d : P) (s : P → ℝ)
    (hs : ∀ t ∈ S, t = z + s t • d) : δ S = meanWidth S := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hS
  rw [Finset.mem_coe] at hp hq
  obtain ⟨a, ha, hamin⟩ := S.exists_min_image s ⟨p, hp⟩
  obtain ⟨b, hb, hbmax⟩ := S.exists_max_image s ⟨p, hp⟩
  have hlt : s a < s b := by
    rcases (hamin b hb).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hpq
      have e1 : s p = s q := by
        linarith [hamin p hp, hamin q hq, hbmax p hp, hbmax q hq]
      rw [hs p hp, hs q hq, e1]
  have hab : a ≠ b := fun e' => by rw [e'] at hlt; exact lt_irrefl _ hlt
  have seg : ∀ x y r : ℝ, x ≤ r → r ≤ y → x < y →
      z + r • d ∈ segment ℝ (z + x • d) (z + y • d) := by
    intro x y r h1 h2 h3
    have h4 : 0 < y - x := sub_pos.mpr h3
    refine ⟨(y - r) / (y - x), (r - x) / (y - x), div_nonneg (by linarith) h4.le,
      div_nonneg (by linarith) h4.le, by field_simp; ring, ?_⟩
    have c1 : (y - r) / (y - x) + (r - x) / (y - x) = 1 := by field_simp; ring
    have c2 : (y - r) / (y - x) * x + (r - x) / (y - x) * y = r := by field_simp; ring
    calc _ = ((y - r) / (y - x) + (r - x) / (y - x)) • z
          + ((y - r) / (y - x) * x + (r - x) / (y - x) * y) • d := by module
      _ = _ := by rw [c1, c2, one_smul]
  refine shared_plane_unique_triangle h (a := a) (b := b) (c := b) (fun e' => hab e'.1) ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · intro t ht
    rw [Finset.mem_coe] at ht
    have h1 := seg (s a) (s b) (s t) (hamin t ht) (hbmax t ht) hlt
    rw [← hs a ha, ← hs b hb, ← hs t ht] at h1
    exact segment_subset_convexHull (by simp) (by simp) h1

/-- 角を切る一段：`z` から見て `T` が `a, b` の張る角の中にあり、`z' = z + τ(b - z)` と `a` を通る
直線の向こう側に `T` が全部あれば、`z` を `z'` に取り替えても超過は減らない。 -/
theorem excess_step {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} {z a b : P} {α β : P → ℝ} (ha : a ∈ T) (hb : b ∈ T) (hz : z ∉ T)
    (hind : ∀ x y : ℝ, x • (a - z) + y • (b - z) = 0 → x = 0 ∧ y = 0)
    (hT : ∀ t ∈ T, t = z + α t • (a - z) + β t • (b - z))
    (hα : ∀ t ∈ T, 0 ≤ α t) (hβ : ∀ t ∈ T, 0 ≤ β t)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ t ∈ T, τ * (1 - α t) ≤ β t) :
    δ (insert z T) - meanWidth (insert z T)
      ≤ δ (insert (z + τ • (b - z)) T) - meanWidth (insert (z + τ • (b - z)) T) := by
  set z' := z + τ • (b - z) with hz'
  have hza : a ≠ z := fun e' => hz (e' ▸ ha)
  have hzz' : z ≠ z' := by
    intro e'
    have h1 := hind 0 τ (by
      have : τ • (b - z) = z' - z := by rw [hz']; abel
      rw [this, ← e']; simp)
    exact hτ0.ne' h1.2
  have haz' : a ≠ z' := by
    intro e'
    have h1 := hind 1 (-τ) (by
      have : (1 : ℝ) • (a - z) + (-τ) • (b - z) = a - z' := by rw [hz']; module
      rw [this, ← e', sub_self])
    exact one_ne_zero h1.1
  have hint : insert z' T ∩ {a, z', z} = {a, z'} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr h2
      · subst h2
        rcases h1 with h1 | h1
        · exact Or.inr h1
        · exact absurd h1 hz
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ha, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have huni : insert z' T ∪ {a, z', z} = insert z' (insert z T) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h1 | h1) | h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr (h1 ▸ ha))
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · tauto
  have hcut := excess_cut h (A := insert z' T) (B := {a, z', z}) ⟨a, by rw [hint]; simp⟩ (by
    rw [hint]
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨v, right_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨z', right_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
    · rcases hu with rfl | hu
      · exact ⟨z', left_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
      · have h1 := hα u hu
        have h2 := hβ u hu
        have h3 := hτ u hu
        have h4 := hT u hu
        generalize α u = A at h1 h3 h4
        generalize β u = B at h2 h3 h4
        have hD : 0 < τ * A + B := by nlinarith
        have c1 : τ * A / (τ * A + B) + B / (τ * A + B) = 1 := by field_simp
        refine ⟨(τ * A / (τ * A + B)) • a + (B / (τ * A + B)) • z', ?_, ?_⟩
        · refine ⟨τ / (τ * A + B), 1 - τ / (τ * A + B), by positivity, ?_, by ring, ?_⟩
          · rw [sub_nonneg, div_le_one hD]; nlinarith
          · have c2 : τ / (τ * A + B) * A = τ * A / (τ * A + B) := by ring
            have c3 : τ / (τ * A + B) * B = B / (τ * A + B) * τ := by ring
            have c4 : B / (τ * A + B) = 1 - τ * A / (τ * A + B) := by linarith
            calc _ = v + (τ / (τ * A + B) * A) • (a - v) + (τ / (τ * A + B) * B) • (b - v) := by
                  rw [h4]; module
              _ = _ := by
                  rw [c2, c3, hz']
                  rw [c4]
                  module
        · exact segment_subset_convexHull (by simp) (by simp)
            ⟨_, _, by positivity, by positivity, c1, rfl⟩)
  rw [hint, huni] at hcut
  have hseg : z' ∈ convexHull ℝ (({z, b} : Finset P) : Set P) := by
    refine segment_subset_convexHull (x := z) (y := b) (by simp) (by simp)
      ⟨1 - τ, τ, by linarith, hτ0.le, by ring, ?_⟩
    rw [hz']; module
  have hsub : ({z, b} : Finset P) ⊆ insert z T := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hb
  rw [hull_free h (insert z T) {z, b} ⟨z, by simp⟩ hsub z' hseg,
    hull_free shared_meanWidth (insert z T) {z, b} ⟨z, by simp⟩ hsub z' hseg] at hcut
  have p1 := h.two a z' haz'
  have p2 := meanWidth_pair a z'
  have t1 := triangle_delta_eq h a z' z (fun e' => haz' e'.1)
  have t2 := triangle_delta_eq shared_meanWidth a z' z (fun e' => haz' e'.1)
  try simp only at p1
  linarith

/-- `z` から見て `T` が `a, b` の張る角の中にあれば、`z` を足しても超過は増えない。
線分 `ab` より手前にある点の個数の帰納法。 -/
theorem excess_insert_cone {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    (T : Finset P) : ∀ (n : ℕ) (z a b : P) (α β : P → ℝ), a ∈ T → b ∈ T → z ∉ T →
      α b = 0 → β b = 1 →
      (∀ x y : ℝ, x • (a - z) + y • (b - z) = 0 → x = 0 ∧ y = 0) →
      (∀ t ∈ T, t = z + α t • (a - z) + β t • (b - z)) →
      (∀ t ∈ T, 0 ≤ α t) → (∀ t ∈ T, 0 ≤ β t) →
      (∀ t ∈ T, β t = 0 → 1 ≤ α t) → (∀ t ∈ T, α t = 0 → 1 ≤ β t) →
      (T.filter fun t => α t + β t < 1).card < n →
      δ (insert z T) - meanWidth (insert z T) ≤ δ T - meanWidth T := by
  intro n
  induction n with
  | zero => intro z a b α β _ _ _ _ _ _ _ _ _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro z a b α β ha hb hz hαb hβb hind hT hα hβ hβ0 hα0 hn
    obtain ⟨w₀, hw₀, hmin⟩ := (T.filter fun t => α t < 1).exists_min_image
      (fun t => β t / (1 - α t)) ⟨b, by simp [hb, hαb]⟩
    set τ := β w₀ / (1 - α w₀) with hτdef
    obtain ⟨w, hw, hwmin⟩ := (T.filter fun t => α t < 1 ∧ β t / (1 - α t) = τ).exists_min_image α
      ⟨w₀, by rw [Finset.mem_filter] at hw₀ ⊢; exact ⟨hw₀.1, hw₀.2, rfl⟩⟩
    rw [Finset.mem_filter] at hw
    obtain ⟨hwT, hw1, hwτ⟩ := hw
    have hw1' : 0 < 1 - α w := by linarith
    have hβw : β w = τ * (1 - α w) := by rw [← hwτ]; field_simp
    have hτ0 : 0 < τ := by
      rw [← hwτ]
      refine div_pos (lt_of_le_of_ne (hβ w hwT) fun e' => ?_) hw1'
      linarith [hβ0 w hwT e'.symm]
    have hτ1 : τ ≤ 1 := by
      have := hmin b (by simp [hb, hαb])
      simpa [hαb, hβb] using this
    have hτ : ∀ t ∈ T, τ * (1 - α t) ≤ β t := by
      intro t ht
      by_cases h1 : α t < 1
      · have := hmin t (by simp [ht, h1])
        rwa [le_div_iff₀ (by linarith)] at this
      · have := hβ t ht
        nlinarith
    have hstep := excess_step h ha hb hz hind hT hα hβ hτ0 hτ1 hτ
    rcases hτ1.lt_or_eq with hlt | heq
    swap
    · rw [heq, one_smul, add_sub_cancel, Finset.insert_eq_of_mem hb] at hstep
      exact hstep
    refine hstep.trans ?_
    set z' := z + τ • (b - z) with hz'
    have hαw : 0 < α w := by
      refine lt_of_le_of_ne (hα w hwT) fun e' => ?_
      have h1 := hα0 w hwT e'.symm
      rw [hβw, ← e'] at h1
      linarith
    have h1τ : 0 < 1 - τ := by linarith
    have e1 : w - z' = α w • (a - z) + (β w - τ) • (b - z) := by
      calc w - z' = (z + α w • (a - z) + β w • (b - z)) - z' := by rw [← hT w hwT]
        _ = _ := by rw [hz']; module
    have e2 : b - z' = (1 - τ) • (b - z) := by rw [hz']; module
    have hz'T : z' ∉ T := by
      intro hmem
      have h1 := hind (α z') (β z' - τ) (by
        calc _ = (z + α z' • (a - z) + β z' • (b - z)) - (z + τ • (b - z)) := by module
          _ = 0 := by rw [← hT z' hmem, ← hz', sub_self])
      linarith [hα0 z' hmem h1.1, h1.2]
    refine ih z' w b (fun t => α t / α w) (fun t => (β t - τ + τ * α t) / (1 - τ)) hwT hb hz'T
      (by simp [hαb]) (by simp only [hαb, hβb]; field_simp; ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y hxy
      rw [e1, e2] at hxy
      have h1 := hind (x * α w) (x * (β w - τ) + y * (1 - τ)) (by rw [← hxy]; module)
      have hx : x = 0 := (mul_eq_zero.mp h1.1).resolve_right hαw.ne'
      have h2 := h1.2
      rw [hx, zero_mul, zero_add] at h2
      exact ⟨hx, (mul_eq_zero.mp h2).resolve_right h1τ.ne'⟩
    · intro t ht
      have c1 : α t / α w * α w = α t := by field_simp
      have c2 : τ + α t / α w * (β w - τ) + (β t - τ + τ * α t) / (1 - τ) * (1 - τ) = β t := by
        rw [hβw]; field_simp; ring
      have key : z' + (α t / α w) • (w - z') + ((β t - τ + τ * α t) / (1 - τ)) • (b - z')
          = z + (α t / α w * α w) • (a - z)
            + (τ + α t / α w * (β w - τ) + (β t - τ + τ * α t) / (1 - τ) * (1 - τ)) • (b - z) := by
        rw [e1, e2, hz']; module
      rw [key, c1, c2]
      exact hT t ht
    · intro t ht
      exact div_nonneg (hα t ht) hαw.le
    · intro t ht
      exact div_nonneg (by linarith [hτ t ht]) h1τ.le
    · intro t ht h0
      have h1 : β t - τ + τ * α t = 0 := (div_eq_zero_iff.mp h0).resolve_right h1τ.ne'
      rw [le_div_iff₀ hαw, one_mul]
      by_cases h2 : α t < 1
      · refine hwmin t (Finset.mem_filter.mpr ⟨ht, h2, ?_⟩)
        rw [div_eq_iff (by linarith)]
        linarith
      · linarith
    · intro t ht h0
      have h1 : α t = 0 := (div_eq_zero_iff.mp h0).resolve_right hαw.ne'
      have h2 := hα0 t ht h1
      rw [le_div_iff₀ h1τ, h1]
      linarith
    · refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp hn)
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, Finset.mem_filter.mpr ⟨hwT, ?_⟩, ?_⟩
        · rw [hβw]; nlinarith
        · rw [Finset.mem_filter, not_and, not_lt]
          intro _
          have h1 : β w - τ + τ * α w = 0 := by rw [hβw]; ring
          rw [h1, zero_div, div_self hαw.ne', add_zero]
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨ht.1, ?_⟩
        have h1 := ht.2
        have h2 : α t ≤ α t / α w := by
          rw [le_div_iff₀ hαw]; nlinarith [hα t ht.1]
        have h3 : (β t - τ + τ * α t) / (1 - τ) < 1 - α t := by linarith
        rw [div_lt_iff₀ h1τ] at h3
        nlinarith

omit [DecidableEq P] in
/-- 凸包の外の点は一次関数で分けられる（座標の形）。 -/
theorem exists_separating {T : Finset P} {z : P} (hz : z ∉ convexHull ℝ (T : Set P)) :
    ∃ m n : ℝ, ∀ t ∈ T, 0 < m * (t 0 - z 0) + n * (t 1 - z 1) := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (T : Set P))
    (T.finite_toSet.isClosed_convexHull ℝ) hz
  refine ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1), fun t ht => ?_⟩
  have h1 := hf t (subset_convexHull ℝ _ ht)
  have h2 : t - z = (t 0 - z 0) • (EuclideanSpace.single 0 1 : P)
      + (t 1 - z 1) • (EuclideanSpace.single 1 1 : P) := by
    ext i; fin_cases i <;> simp
  have h3 : f t - f z = (t 0 - z 0) * f (EuclideanSpace.single 0 1)
      + (t 1 - z 1) * f (EuclideanSpace.single 1 1) := by
    rw [← map_sub, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

/-- 2 点以上の有限集合にどんな点を足しても、超過 `δ - meanWidth` は増えない。 -/
theorem excess_insert {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} (hT2 : (T : Set P).Nontrivial) (z : P) :
    δ (insert z T) - meanWidth (insert z T) ≤ δ T - meanWidth T := by
  have hTne : T.Nonempty := Finset.coe_nonempty.mp hT2.nonempty
  by_cases hz : z ∈ convexHull ℝ (T : Set P)
  · rw [hull_free h T T hTne (Finset.Subset.refl T) z hz,
      hull_free shared_meanWidth T T hTne (Finset.Subset.refl T) z hz]
  have hzT : z ∉ T := fun h1 => hz (subset_convexHull ℝ _ h1)
  obtain ⟨m, n, hX⟩ := exists_separating hz
  set X : P → ℝ := fun t => m * (t 0 - z 0) + n * (t 1 - z 1) with hXdef
  set Y : P → ℝ := fun t => -n * (t 0 - z 0) + m * (t 1 - z 1) with hYdef
  set s : P → ℝ := fun t => Y t / X t with hs
  have hYs : ∀ t ∈ T, Y t = s t * X t := by
    intro t ht
    have := (hX t ht).ne'
    simp only [hs]
    rw [div_mul_cancel₀ _ this]
  have hN : 0 < m ^ 2 + n ^ 2 := by
    obtain ⟨t, ht⟩ := hTne
    have h1 := hX t ht
    by_contra hc
    have h2 : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have h3 : n = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    simp [h2, h3] at h1
  -- `(X, Y)` の座標で等式を確かめればよい
  have coord : ∀ (t a b : P) (x y : ℝ), X t = x * X a + y * X b → Y t = x * Y a + y * Y b →
      t = z + x • (a - z) + y • (b - z) := by
    intro t a b x y h1 h2
    simp only [hXdef, hYdef] at h1 h2
    ext i
    fin_cases i
    · simp
      apply mul_left_cancel₀ hN.ne'
      linear_combination m * h1 - n * h2
    · simp
      apply mul_left_cancel₀ hN.ne'
      linear_combination n * h1 + m * h2
  -- 傾きの最小・最大（同点なら近い方）
  obtain ⟨a₀, ha₀, ha₀m⟩ := T.exists_min_image s hTne
  obtain ⟨b₀, hb₀, hb₀m⟩ := T.exists_max_image s hTne
  obtain ⟨a, ha, ham⟩ := (T.filter fun t => s t = s a₀).exists_min_image X
    ⟨a₀, by simp [ha₀]⟩
  obtain ⟨b, hb, hbm⟩ := (T.filter fun t => s t = s b₀).exists_min_image X
    ⟨b₀, by simp [hb₀]⟩
  rw [Finset.mem_filter] at ha hb
  obtain ⟨haT, has⟩ := ha
  obtain ⟨hbT, hbs⟩ := hb
  rw [← has] at ha₀m ham
  rw [← hbs] at hb₀m hbm
  have hXa := hX a haT
  have hXb := hX b hbT
  change 0 < X a at hXa
  change 0 < X b at hXb
  rcases (ha₀m b hbT).lt_or_eq with hlt | heq
  · have hd : 0 < s b - s a := sub_pos.mpr hlt
    refine excess_insert_cone h T _ z a b
      (fun t => X t * (s b - s t) / (X a * (s b - s a)))
      (fun t => X t * (s t - s a) / (X b * (s b - s a)))
      haT hbT hzT (by simp) (by field_simp) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.lt_succ_self _)
    · intro x y hxy
      have h0 := congrArg (fun v : P => v 0) hxy
      have h1 := congrArg (fun v : P => v 1) hxy
      simp at h0 h1
      have g1 : x * X a + y * X b = 0 := by
        simp only [hXdef]; linear_combination m * h0 + n * h1
      have g2 : x * Y a + y * Y b = 0 := by
        simp only [hYdef]; linear_combination -n * h0 + m * h1
      rw [hYs a haT, hYs b hbT] at g2
      have g3 : y * (X b * (s b - s a)) = 0 := by linear_combination g2 - s a * g1
      have hy := (mul_eq_zero.mp g3).resolve_right (mul_pos hXb hd).ne'
      rw [hy, zero_mul, add_zero] at g1
      exact ⟨(mul_eq_zero.mp g1).resolve_right hXa.ne', hy⟩
    · intro t ht
      apply coord
      · field_simp; ring
      · rw [hYs t ht, hYs a haT, hYs b hbT]
        field_simp; ring
    · intro t ht
      exact div_nonneg (mul_nonneg (hX t ht).le (by linarith [hb₀m t ht])) (mul_pos hXa hd).le
    · intro t ht
      exact div_nonneg (mul_nonneg (hX t ht).le (by linarith [ha₀m t ht])) (mul_pos hXb hd).le
    · intro t ht h0
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hXb hd).ne'
      have h2 : s t = s a := by
        linarith [(mul_eq_zero.mp h1).resolve_left (hX t ht).ne']
      rw [h2, le_div_iff₀ (mul_pos hXa hd), one_mul]
      exact mul_le_mul_of_nonneg_right (ham t (Finset.mem_filter.mpr ⟨ht, h2⟩)) hd.le
    · intro t ht h0
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hXa hd).ne'
      have h2 : s t = s b := by
        linarith [(mul_eq_zero.mp h1).resolve_left (hX t ht).ne']
      rw [h2, le_div_iff₀ (mul_pos hXb hd), one_mul]
      exact mul_le_mul_of_nonneg_right (hbm t (Finset.mem_filter.mpr ⟨ht, h2⟩)) hd.le
  · -- 全部が `z` から出る一本の半直線の上
    have hline : ∀ t ∈ insert z T, t = z + (X t / X a) • (a - z) := by
      intro t ht
      have h1 : Y t = X t / X a * Y a := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [hXdef, hYdef]
        · have h2 : s t = s a := le_antisymm (heq ▸ hb₀m t ht) (ha₀m t ht)
          rw [hYs t ht, hYs a haT, h2]; field_simp
      have h2 := coord t a a (X t / X a) 0 (by field_simp; ring) (by rw [h1]; ring)
      rwa [zero_smul, add_zero] at h2
    have h1 := shared_plane_unique_line h hT2 z (a - z) (fun t => X t / X a)
      fun t ht => hline t (Finset.mem_insert_of_mem ht)
    have h2 := shared_plane_unique_line h
      (hT2.mono (by simp : (T : Set P) ⊆ (insert z T : Finset P))) z (a - z)
      (fun t => X t / X a) hline
    rw [h1, h2]; simp

/-- `excess_insert` の繰り返し。 -/
theorem excess_union {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} (hT2 : (T : Set P).Nontrivial) (U : Finset P) :
    δ (U ∪ T) - meanWidth (U ∪ T) ≤ δ T - meanWidth T := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert z U _ ih =>
    rw [Finset.insert_union]
    refine (excess_insert h (hT2.mono ?_) z).trans ih
    exact_mod_cast Finset.subset_union_right

omit [DecidableEq P] in
/-- どの有限集合も大きな三角形に入る。 -/
theorem exists_big_triangle (S : Finset P) : ∃ a b c : P, a ≠ b ∧
    (S : Set P) ⊆ convexHull ℝ ({a, b, c} : Set P) := by
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ S, ‖t‖ ≤ R := by
    obtain ⟨R, hR⟩ := S.finite_toSet.isBounded.exists_norm_le
    exact ⟨max 1 R, le_max_left _ _, fun t ht => (hR t ht).trans (le_max_right _ _)⟩
  have hR0 : (0 : ℝ) < 4 * R := by linarith
  refine ⟨!₂[-R, -R], !₂[3 * R, -R], !₂[-R, 3 * R], ?_, ?_⟩
  · intro e'
    have := congrArg (fun v : P => v 0) e'
    simp at this
    linarith
  · intro t ht
    have h0 := abs_le.mp ((PiLp.norm_apply_le t 0).trans (hR t ht))
    have h1 := abs_le.mp ((PiLp.norm_apply_le t 1).trans (hR t ht))
    rw [convexHull_insert (by simp), mem_convexJoin]
    simp only [Set.mem_singleton_iff, exists_eq_left, convexHull_pair]
    by_cases hc : t 0 + R + (t 1 + R) = 0
    · refine ⟨_, left_mem_segment ℝ _ _, ?_⟩
      have e0 : t 0 = -R := by linarith [h0.1, h1.1]
      have e1 : t 1 = -R := by linarith [h0.1, h1.1]
      have : t = !₂[-R, -R] := by ext i; fin_cases i <;> simp [e0, e1]
      rw [this]
      exact left_mem_segment ℝ _ _
    · have hD : 0 < t 0 + R + (t 1 + R) :=
        lt_of_le_of_ne (by linarith [h0.1, h1.1]) (Ne.symm hc)
      refine ⟨((t 0 + R) / (t 0 + R + (t 1 + R))) • !₂[3 * R, -R]
        + ((t 1 + R) / (t 0 + R + (t 1 + R))) • !₂[-R, 3 * R],
        ⟨_, _, div_nonneg (by linarith [h0.1]) hD.le, div_nonneg (by linarith [h1.1]) hD.le,
          by field_simp, rfl⟩, ?_⟩
      refine ⟨1 - (t 0 + R + (t 1 + R)) / (4 * R), (t 0 + R + (t 1 + R)) / (4 * R), ?_,
        by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hR0]; linarith [h0.2, h1.2]
      · ext i
        fin_cases i
        · simp; field_simp; ring
        · simp; field_simp; ring

/-- **定理 C**（記録 §4.2）：平面の上の `Shared` は平均の幅ただ一つ。2 点以上を含むどの有限集合でも
`δ S = meanWidth S`。1 点の値は `Shared` から決まらないので除く。 -/
theorem shared_plane_unique {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S : Finset P} (hS : (S : Set P).Nontrivial) : δ S = meanWidth S := by
  apply le_antisymm
  · obtain ⟨a, ha, b, hb, hab⟩ := hS
    have h1 := excess_union h (T := {a, b}) ⟨a, by simp, b, by simp, hab⟩ S
    have h2 := h.two a b hab
    have h3 := meanWidth_pair a b
    have h4 : S ∪ {a, b} = S := Finset.union_eq_left.mpr (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    rw [h4] at h1
    try simp only at h2
    linarith
  · obtain ⟨a, b, c, hab, hsub⟩ := exists_big_triangle S
    have h1 := excess_union h hS {a, b, c}
    have h2 := shared_plane_unique_triangle h (S := {a, b, c} ∪ S) (a := a) (b := b) (c := c)
      (fun e' => hab e'.1) Finset.subset_union_left (by
        rw [Finset.coe_union]
        refine Set.union_subset (subset_convexHull ℝ _) ?_
        simpa using hsub)
    linarith

end PlaneUnique

end PlaneCopy
/-! ## 下端の実現：`Shared` は一意でない

`bookδ` は背の上端 `v` を方向 `θ` によらず一つ選ぶ。方向ごとに別々に選んでよいことにすると、別の `Shared` が
できる。各方向の下限を計算すると、ページも背も消えて「木に高さ分の枝を足したものの直径」になる：
`lowδ S = ½ ∫₀^{π/2} [max_{a,b ∈ S} ((y a + y b) sin θ + τ a b cos θ)
  + max_{a,b ∈ S} (−(y a + y b) sin θ + τ a b cos θ)] dθ`（`τ` は木の距離。`a = b` も許す）。
劣モジュラ性は木の 4 点条件から出る。先端 3 点の値は `2h`。 -/

section Low

/-- 枝の長さ `f` と距離 `g` の「2 点の間の長さ」。 -/
def branch {X : Type*} (f : X → ℝ) (g : X → X → ℝ) (a b : X) : ℝ := f a + f b + g a b

/-- `S` の中の `q` の最大値（空なら 0）。 -/
noncomputable def diamQ {X : Type*} (q : X → X → ℝ) (S : Finset X) : ℝ :=
  if h : (S ×ˢ S).Nonempty then (S ×ˢ S).sup' h (fun p => q p.1 p.2) else 0

section Gen

variable {X : Type*}

theorem le_diamQ (q : X → X → ℝ) {S : Finset X} {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    q a b ≤ diamQ q S := by
  have hm : (a, b) ∈ S ×ˢ S := Finset.mk_mem_product ha hb
  rw [diamQ, dif_pos ⟨_, hm⟩]
  exact Finset.le_sup' (fun p : X × X => q p.1 p.2) hm

theorem exists_diamQ (q : X → X → ℝ) {S : Finset X} (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, diamQ q S = q a b := by
  have hn : (S ×ˢ S).Nonempty := hS.product hS
  obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_sup' hn (fun p : X × X => q p.1 p.2)
  rw [Finset.mem_product] at hp
  exact ⟨p.1, hp.1, p.2, hp.2, by rw [diamQ, dif_pos hn, e]⟩

theorem diamQ_mono (q : X → X → ℝ) {S T : Finset X} (hS : S.Nonempty) (h : S ⊆ T) :
    diamQ q S ≤ diamQ q T := by
  obtain ⟨a, ha, b, hb, e⟩ := exists_diamQ q hS
  rw [e]
  exact le_diamQ q (h ha) (h hb)

/-- 4 点条件を満たす `q` の直径は劣モジュラ。 -/
theorem diamQ_submod [DecidableEq X] {q : X → X → ℝ} (hs : ∀ a b, q a b = q b a)
    (h4 : ∀ a b c d, q a b + q c d ≤ max (q a c + q b d) (q a d + q b c))
    {A B : Finset X} (h : (A ∩ B).Nonempty) :
    diamQ q (A ∪ B) + diamQ q (A ∩ B) ≤ diamQ q A + diamQ q B := by
  have hA := diamQ_mono q h Finset.inter_subset_left
  have hB := diamQ_mono q h Finset.inter_subset_right
  have mixed : ∀ a ∈ A, ∀ b ∈ B, q a b + diamQ q (A ∩ B) ≤ diamQ q A + diamQ q B := by
    intro a ha b hb
    obtain ⟨z, hz, w, hw, e⟩ := exists_diamQ q h
    rw [Finset.mem_inter] at hz hw
    rw [e]
    refine (h4 a b z w).trans (max_le ?_ ?_)
    · exact add_le_add (le_diamQ q ha hz.1) (le_diamQ q hb hw.2)
    · exact add_le_add (le_diamQ q ha hw.1) (le_diamQ q hb hz.2)
  obtain ⟨a, ha, b, hb, e⟩ := exists_diamQ q
    (h.mono (Finset.inter_subset_left.trans Finset.subset_union_left) : (A ∪ B).Nonempty)
  rw [e]
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · linarith [le_diamQ q ha hb]
  · exact mixed a ha b hb
  · rw [hs]; exact mixed b hb a ha
  · linarith [le_diamQ q ha hb]

/-- 2 点の長さ `max (g a b) |f a − f b|`（`g ≥ 0` のとき）を絶対値で書いたもの。 -/
noncomputable def pairLen (f : X → ℝ) (g : X → X → ℝ) (a b : X) : ℝ :=
  (|g a b + (f a - f b)| + |g a b - (f a - f b)|) / 2

theorem pairLen_ge (f : X → ℝ) (g : X → X → ℝ) (a b : X) :
    g a b ≤ pairLen f g a b ∧ f a - f b ≤ pairLen f g a b ∧ f b - f a ≤ pairLen f g a b := by
  have h1 := le_abs_self (g a b + (f a - f b))
  have h2 := le_abs_self (g a b - (f a - f b))
  have h3 := neg_abs_le (g a b + (f a - f b))
  have h4 := neg_abs_le (g a b - (f a - f b))
  unfold pairLen
  refine ⟨?_, ?_, ?_⟩ <;> linarith

variable [DecidableEq X]

/-- 上と下の直径の和は、3 点の「長さ」の和以下。 -/
theorem diamQ_three {f : X → ℝ} {g : X → X → ℝ} (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0)
    (ht : ∀ a b c, g a c ≤ g a b + g b c) (a b c : X) :
    diamQ (branch f g) {a, b, c} + diamQ (branch (fun x => -f x) g) {a, b, c} ≤
      pairLen f g a b + pairLen f g b c + pairLen f g c a := by
  have hne : ({a, b, c} : Finset X).Nonempty := ⟨a, by simp⟩
  obtain ⟨x, hx, y, hy, e1⟩ := exists_diamQ (branch f g) hne
  obtain ⟨z, hz, w, hw, e2⟩ := exists_diamQ (branch (fun x => -f x) g) hne
  rw [e1, e2]
  obtain ⟨p1, p2, p3⟩ := pairLen_ge f g a b
  obtain ⟨q1, q2, q3⟩ := pairLen_ge f g b c
  obtain ⟨r1, r2, r3⟩ := pairLen_ge f g c a
  have t1 := ht a b c
  have t2 := ht b c a
  have t3 := ht c a b
  have za := h0 a
  have zb := h0 b
  have zc := h0 c
  have s1 := hs a b
  have s2 := hs b c
  have s3 := hs c a
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz hw
  unfold branch
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> linarith

/-- 上と下の直径の和は、2 点の「長さ」の 2 倍以上。 -/
theorem diamQ_pair {f : X → ℝ} {g : X → X → ℝ} (h0 : ∀ a, g a a = 0) {a b : X} (hg : 0 ≤ g a b) :
    2 * pairLen f g a b ≤
      diamQ (branch f g) {a, b} + diamQ (branch (fun x => -f x) g) {a, b} := by
  have ha : a ∈ ({a, b} : Finset X) := by simp
  have hb : b ∈ ({a, b} : Finset X) := by simp
  have u1 := le_diamQ (branch f g) ha hb
  have u2 := le_diamQ (branch f g) ha ha
  have u3 := le_diamQ (branch f g) hb hb
  have l1 := le_diamQ (branch (fun x => -f x) g) ha hb
  have l2 := le_diamQ (branch (fun x => -f x) g) ha ha
  have l3 := le_diamQ (branch (fun x => -f x) g) hb hb
  unfold branch at u1 u2 u3 l1 l2 l3
  rw [h0] at u2 u3 l2 l3
  unfold pairLen branch
  rcases abs_cases (g a b + (f a - f b)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (g a b - (f a - f b)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> linarith

omit [DecidableEq X] in
theorem diamQ_cont {q : ℝ → X → X → ℝ} (hq : ∀ a b, Continuous fun θ => q θ a b) (S : Finset X) :
    Continuous fun θ => diamQ (q θ) S := by
  unfold diamQ
  split_ifs with h
  · exact Continuous.finset_sup'_apply h fun p _ => hq p.1 p.2
  · exact continuous_const

omit [DecidableEq X] in
/-- 四分の一周の積分。 -/
theorem int_quarter (p q : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), (|p * cos θ + q * sin θ| + |p * cos θ - q * sin θ|) =
      2 * √(p ^ 2 + q ^ 2) := by
  have hc : Continuous fun θ => |p * cos θ + q * sin θ| := by fun_prop
  have hc' : Continuous fun θ => |p * cos θ - q * sin θ| := by fun_prop
  have h1 : ∫ θ in (0 : ℝ)..(π / 2), |p * cos θ - q * sin θ| =
      ∫ θ in (π / 2)..π, |p * cos θ + q * sin θ| := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun θ => |p * cos θ + q * sin θ|) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [cos_pi_sub, sin_pi_sub]
    rw [← abs_neg]
    congr 1
    ring
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h1,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), int_abs]

/-- 方向ごとに背の上端を選び直した共有の値段。`τ` は木の距離、`y` は高さ。 -/
noncomputable def lowδ (τ : X → X → ℝ) (y : X → ℝ) (S : Finset X) : ℝ :=
  1 / 2 * ∫ θ in (0 : ℝ)..(π / 2),
    (diamQ (branch (fun x => y x * sin θ) fun a b => τ a b * cos θ) S +
      diamQ (branch (fun x => -(y x * sin θ)) fun a b => τ a b * cos θ) S)

omit [DecidableEq X] in
theorem low_cont (τ : X → X → ℝ) (y : X → ℝ) (S : Finset X) : Continuous fun θ =>
    (diamQ (branch (fun x => y x * sin θ) fun a b => τ a b * cos θ) S +
      diamQ (branch (fun x => -(y x * sin θ)) fun a b => τ a b * cos θ) S) :=
  (diamQ_cont (q := fun θ => branch (fun x => y x * sin θ) fun a b => τ a b * cos θ)
    (fun a b => by unfold branch; fun_prop) S).add
  (diamQ_cont (q := fun θ => branch (fun x => -(y x * sin θ)) fun a b => τ a b * cos θ)
    (fun a b => by unfold branch; fun_prop) S)

omit [DecidableEq X] in
theorem quarterMono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, 0 ≤ cos θ → f θ ≤ g θ) :
    ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ ∫ θ in (0 : ℝ)..(π / 2), g θ :=
  intervalIntegral.integral_mono_on (by positivity) (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun θ hθ =>
      h θ (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)

/-- 4 点条件を満たす（擬）距離 `τ` と高さ `y` について、`lowδ` は ℓ2 の距離で `Shared`。 -/
theorem shared_low {τ : X → X → ℝ} (y : X → ℝ) (hs : ∀ a b, τ a b = τ b a) (h0 : ∀ a, τ a a = 0)
    (ht : ∀ a b c, τ a c ≤ τ a b + τ b c)
    (h4 : ∀ a b c d, τ a b + τ c d ≤ max (τ a c + τ b d) (τ a d + τ b c)) :
    Shared (fun a b => √(τ a b ^ 2 + (y a - y b) ^ 2)) (lowδ τ y) := by
  have hsym : ∀ a b, √(τ a b ^ 2 + (y a - y b) ^ 2) = √(τ b a ^ 2 + (y b - y a) ^ 2) := by
    intro a b; rw [hs a b]; congr 1; ring
  -- 枝を足しても 4 点条件は残る
  have hq4 : ∀ (f : X → ℝ) (k : ℝ), 0 ≤ k → ∀ a b c d,
      branch f (fun a b => τ a b * k) a b + branch f (fun a b => τ a b * k) c d ≤
        max (branch f (fun a b => τ a b * k) a c + branch f (fun a b => τ a b * k) b d)
          (branch f (fun a b => τ a b * k) a d + branch f (fun a b => τ a b * k) b c) := by
    intro f k hk a b c d
    unfold branch
    rcases le_max_iff.mp (h4 a b c d) with h | h
    · refine le_max_of_le_left ?_
      linarith [mul_le_mul_of_nonneg_right h hk]
    · refine le_max_of_le_right ?_
      linarith [mul_le_mul_of_nonneg_right h hk]
  have hqs : ∀ (f : X → ℝ) (k : ℝ), ∀ a b,
      branch f (fun a b => τ a b * k) a b = branch f (fun a b => τ a b * k) b a := by
    intro f k a b; unfold branch; simp only [hs a b]; ring
  have hlen : ∀ a b, ∫ θ in (0 : ℝ)..(π / 2),
      pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b =
        √(τ a b ^ 2 + (y a - y b) ^ 2) := by
    intro a b
    have e : ∀ θ, pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b =
        1 / 2 * (|τ a b * cos θ + (y a - y b) * sin θ| + |τ a b * cos θ - (y a - y b) * sin θ|) := by
      intro θ
      unfold pairLen
      rw [← sub_mul]
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_quarter]
    ring
  have hlc : ∀ a b, Continuous fun θ =>
      pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b := by
    intro a b; unfold pairLen; fun_prop
  have h3 : ∀ a b c : X, 2 * lowδ τ y {a, b, c} ≤ √(τ a b ^ 2 + (y a - y b) ^ 2) +
      √(τ b c ^ 2 + (y b - y c) ^ 2) + √(τ c a ^ 2 + (y c - y a) ^ 2) := by
    intro a b c
    have hc2 : Continuous fun θ => pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b +
        pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) b c := (hlc a b).add (hlc b c)
    have hc3 : Continuous fun θ => pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b +
        pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) b c +
        pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) c a := hc2.add (hlc c a)
    have h := quarterMono (low_cont τ y {a, b, c}) hc3
      fun θ hθ => diamQ_three (f := fun x => y x * sin θ) (g := fun a b => τ a b * cos θ)
        (fun a b => by simp only [hs a b]) (fun a => by simp only [h0, zero_mul])
        (fun a b c => by
          have := mul_le_mul_of_nonneg_right (ht a b c) hθ
          linarith) a b c
    rw [intervalIntegral.integral_add (hc2.intervalIntegrable _ _)
        ((hlc c a).intervalIntegrable _ _),
      intervalIntegral.integral_add ((hlc a b).intervalIntegrable _ _)
        ((hlc b c).intervalIntegrable _ _), hlen, hlen, hlen] at h
    unfold lowδ
    linarith
  refine ⟨fun S T h => ?_, fun A B h => ?_, fun a b _ => le_antisymm ?_ ?_,
    fun a b c _ _ _ => h3 a b c, hsym⟩
  · unfold lowδ
    refine mul_le_mul_of_nonneg_left (quarterMono (low_cont τ y S) (low_cont τ y T)
      fun θ _ => ?_) (by norm_num)
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact le_rfl
      · have h1 := le_diamQ (branch (fun x => y x * sin θ) fun a b => τ a b * cos θ) hx hx
        have h2 := le_diamQ (branch (fun x => -(y x * sin θ)) fun a b => τ a b * cos θ) hx hx
        have e : ∀ q : X → X → ℝ, diamQ q ∅ = 0 := fun q => by simp [diamQ]
        rw [e, e]
        unfold branch at h1 h2
        simp only [h0] at h1 h2
        unfold branch
        linarith
    · exact add_le_add (diamQ_mono _ hS h) (diamQ_mono _ hS h)
  · have hk := quarterMono ((low_cont τ y (A ∪ B)).add (low_cont τ y (A ∩ B)))
      ((low_cont τ y A).add (low_cont τ y B)) fun θ hθ => by
        have h1 := diamQ_submod (hqs (fun x => y x * sin θ) (cos θ))
          (hq4 (fun x => y x * sin θ) (cos θ) hθ) h
        have h2 := diamQ_submod (hqs (fun x => -(y x * sin θ)) (cos θ))
          (hq4 (fun x => -(y x * sin θ)) (cos θ) hθ) h
        simp only [Pi.add_apply]
        linarith
    simp only [Pi.add_apply] at hk
    rw [intervalIntegral.integral_add ((low_cont τ y _).intervalIntegrable _ _)
        ((low_cont τ y _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((low_cont τ y _).intervalIntegrable _ _)
        ((low_cont τ y _).intervalIntegrable _ _)] at hk
    unfold lowδ
    linarith
  · have h := h3 a b b
    rw [show ({a, b, b} : Finset X) = {a, b} by simp, hsym b a, h0 b, sub_self] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero] at h
    linarith
  · have hc2 : Continuous fun θ => 2 * pairLen (fun x => y x * sin θ) (fun a b => τ a b * cos θ) a b :=
      continuous_const.mul (hlc a b)
    have h := quarterMono hc2 (low_cont τ y {a, b})
      fun θ hθ => diamQ_pair (f := fun x => y x * sin θ) (g := fun a b => τ a b * cos θ)
        (fun a => by simp only [h0, zero_mul])
        (mul_nonneg (by linarith [ht a b a, h0 a, hs a b]) hθ)
    rw [intervalIntegral.integral_const_mul, hlen] at h
    unfold lowδ
    linarith

end Gen

/-- 星型の木は 4 点条件を満たす。 -/
theorem star_four {ι : Type} [Fintype ι] [DecidableEq ι] (x y z w : Star ι) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) := by
  have S : ∀ (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
      a - b ≤ dist (pt i a ha) (pt j b hb) ∧ b - a ≤ dist (pt i a ha) (pt j b hb) := by
    intro i j a b ha hb
    rw [dist_pt]
    split_ifs
    · exact ⟨le_abs_self _, by linarith [neg_abs_le (a - b)]⟩
    · constructor <;> linarith
  have N : ∀ (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), i ≠ j →
      dist (pt i a ha) (pt j b hb) = a + b := fun i j a b ha hb h => by rw [dist_pt, if_neg h]
  have E : ∀ (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), i = j →
      dist (pt i a ha) (pt j b hb) = a - b ∨ dist (pt i a ha) (pt j b hb) = b - a := by
    intro i j a b ha hb h
    rw [dist_pt, if_pos h]
    rcases abs_cases (a - b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  obtain ⟨i, a, ha, rfl⟩ := exists_pt x
  obtain ⟨j, b, hb, rfl⟩ := exists_pt y
  obtain ⟨k, c, hc, rfl⟩ := exists_pt z
  obtain ⟨l, d, hd, rfl⟩ := exists_pt w
  obtain ⟨xz1, xz2⟩ := S i k a c ha hc
  obtain ⟨yw1, yw2⟩ := S j l b d hb hd
  obtain ⟨xw1, xw2⟩ := S i l a d ha hd
  obtain ⟨yz1, yz2⟩ := S j k b c hb hc
  rw [le_max_iff]
  by_contra hc'
  rw [not_or, not_le, not_le] at hc'
  obtain ⟨h1, h2⟩ := hc'
  by_cases hij : i = j <;> by_cases hkl : k = l
  · rcases E i j a b ha hb hij with e | e <;> rcases E k l c d hc hd hkl with e' | e' <;>
      rw [e, e'] at h1 h2 <;> linarith
  · rw [N k l c d hc hd hkl] at h1 h2
    by_cases hik : i = k
    · have hil : i ≠ l := fun h => hkl (hik.symm.trans h)
      have hjl : j ≠ l := fun h => hil (hij.trans h)
      rw [N i l a d ha hd hil] at h2
      rw [N j l b d hb hd hjl] at h1
      rcases E i j a b ha hb hij with e | e <;> rw [e] at h1 h2 <;> linarith
    · have hjk : j ≠ k := fun h => hik (hij.trans h)
      rw [N i k a c ha hc hik] at h1
      rw [N j k b c hb hc hjk] at h2
      rcases E i j a b ha hb hij with e | e <;> rw [e] at h1 h2 <;> linarith
  · rw [N i j a b ha hb hij] at h1 h2
    by_cases hik : i = k
    · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
      have hjl : j ≠ l := fun h => hjk (h.trans hkl.symm)
      rw [N j k b c hb hc hjk] at h2
      rw [N j l b d hb hd hjl] at h1
      rcases E k l c d hc hd hkl with e | e <;> rw [e] at h1 h2 <;> linarith
    · have hil : i ≠ l := fun h => hik (h.trans hkl.symm)
      rw [N i k a c ha hc hik] at h1
      rw [N i l a d ha hd hil] at h2
      rcases E k l c d hc hd hkl with e | e <;> rw [e] at h1 h2 <;> linarith
  · rw [N i j a b ha hb hij, N k l c d hc hd hkl] at h1 h2
    by_cases h : i ≠ k ∧ j ≠ l
    · rw [N i k a c ha hc h.1, N j l b d hb hd h.2] at h1
      linarith
    · have h' : i ≠ l ∧ j ≠ k := by
        rw [not_and_or, not_not, not_not] at h
        rcases h with rfl | rfl
        · exact ⟨hkl, Ne.symm hij⟩
        · exact ⟨hij, Ne.symm hkl⟩
      rw [N i l a d ha hd h'.1, N j k b c hb hc h'.2] at h2
      linarith

/-- 本の上の低い方の値段。 -/
noncomputable def bookLow : Finset Book → ℝ :=
  lowδ (fun a b : Book => dist a.fst b.fst) fun x => x.snd

/-- `bookLow` も本の全体の上で `Shared`。 -/
theorem shared_bookLow [DecidableEq Book] : Shared (fun a b : Book => dist a b) bookLow := by
  have h := shared_low (X := Book) (τ := fun a b => dist a.fst b.fst) (fun x => x.snd)
    (fun a b => dist_comm _ _) (fun a => dist_self _) (fun a b c => dist_triangle _ _ _)
    fun a b c d => star_four _ _ _ _
  have e : (fun a b : Book => dist a b) =
      fun a b : Book => √(dist a.fst b.fst ^ 2 + (a.snd - b.snd) ^ 2) := by
    funext a b
    rw [← Real.sqrt_sq (dist_nonneg (x := a) (y := b)), prod_dist_sq, Real.dist_eq, sq_abs]
  rw [e]
  exact h

theorem dist_tip_fst {h : ℝ} (hh : 0 < h) (i j : Fin 3) :
    dist (tip h i).fst (tip h j).fst = if i = j then 0 else 2 * h := by
  have e := dist_pt i j (max h 0) (max h 0) (le_max_right _ _) (le_max_right _ _)
  rw [sub_self, abs_zero] at e
  change dist (pt i (max h 0) (le_max_right _ _)) (pt j (max h 0) (le_max_right _ _)) = _
  rw [e, max_eq_left hh.le]
  congr 1
  ring

/-- 先端 3 点での値は `2h`（単調性だけから出る下界に一致）。 -/
theorem bookLow_tips [DecidableEq Book] {h : ℝ} (hh : 0 < h) :
    bookLow {tip h 0, tip h 1, tip h 2} = 2 * h := by
  have key : ∀ f : Book → ℝ, (∀ i, f (tip h i) = 0) → ∀ k : ℝ, 0 ≤ k →
      diamQ (branch f fun a b : Book => dist a.fst b.fst * k) {tip h 0, tip h 1, tip h 2} =
        2 * h * k := by
    intro f hf k hk
    have h2 : 0 ≤ 2 * h * k := by positivity
    apply le_antisymm
    · obtain ⟨a, ha, b, hb, e⟩ := exists_diamQ
        (branch f fun a b : Book => dist a.fst b.fst * k)
        (⟨tip h 0, by simp⟩ : ({tip h 0, tip h 1, tip h 2} : Finset Book).Nonempty)
      have mem : ∀ x ∈ ({tip h 0, tip h 1, tip h 2} : Finset Book), ∃ i, x = tip h i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with e | e | e
        exacts [⟨_, e⟩, ⟨_, e⟩, ⟨_, e⟩]
      obtain ⟨i, rfl⟩ := mem a ha
      obtain ⟨j, rfl⟩ := mem b hb
      rw [e, branch, hf, hf, dist_tip_fst hh]
      split_ifs <;> linarith
    · have := le_diamQ (branch f fun a b : Book => dist a.fst b.fst * k)
        (S := {tip h 0, tip h 1, tip h 2}) (a := tip h 0) (b := tip h 1) (by simp) (by simp)
      rw [branch, hf, hf, dist_tip_fst hh, if_neg (by decide)] at this
      linarith
  have e : ∀ i, (tip h i).snd = 0 := fun i => rfl
  have h1 : ∫ θ in (0 : ℝ)..(π / 2),
      (diamQ (branch (fun x : Book => x.snd * sin θ) fun a b => dist a.fst b.fst * cos θ)
          {tip h 0, tip h 1, tip h 2} +
        diamQ (branch (fun x : Book => -(x.snd * sin θ)) fun a b => dist a.fst b.fst * cos θ)
          {tip h 0, tip h 1, tip h 2}) = ∫ θ in (0 : ℝ)..(π / 2), 4 * h * cos θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have hc := cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    rw [key _ (fun i => by rw [e, zero_mul]) _ hc,
      key _ (fun i => by rw [e, zero_mul, neg_zero]) _ hc]
    ring
  unfold bookLow lowδ
  rw [h1, intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two, sin_zero]
  ring

/-- `Shared` な値段の凸結合は `Shared`。 -/
theorem shared_convex {X : Type*} [DecidableEq X] {d : X → X → ℝ} {δ₁ δ₂ : Finset X → ℝ}
    (h₁ : Shared d δ₁) (h₂ : Shared d δ₂) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    Shared d fun S => s * δ₁ S + t * δ₂ S where
  mono S T h := add_le_add (mul_le_mul_of_nonneg_left (h₁.mono S T h) hs)
    (mul_le_mul_of_nonneg_left (h₂.mono S T h) ht)
  submod A B h := by
    linarith [mul_le_mul_of_nonneg_left (h₁.submod A B h) hs,
      mul_le_mul_of_nonneg_left (h₂.submod A B h) ht]
  two a b h := by rw [h₁.two a b h, h₂.two a b h, ← add_mul, hst, one_mul]
  three a b z h1 h2 h3 := by
    have e : d a b + d b z + d z a = s * (d a b + d b z + d z a) + t * (d a b + d b z + d z a) := by
      rw [← add_mul, hst, one_mul]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (h₁.three a b z h1 h2 h3) hs,
      mul_le_mul_of_nonneg_left (h₂.three a b z h1 h2 h3) ht]
  symm := h₁.symm

/-- 本の上の `Shared` は一意でない。 -/
theorem bookLow_ne_bookδ [DecidableEq Book] : bookLow ≠ bookδ := by
  intro e
  have h1 := bookLow_tips one_pos
  rw [e, bookδ_tips one_pos] at h1
  have : √2 = 1 := by linarith
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [this] at h2
  norm_num at h2

end Low
/-! ## 最大性：どの `Shared` も `bookδ` 以下

筋（記録 §2 を、凸集合を使わない形にしたもの）：背の 2 点 `u = (背, v)`、`u' = (背, l)`（`l < v`）を足し、
ページごとに分けて 2 回貼る。各ページは平面に入るので値段は平均の幅で一意（`shared_plane_unique`）、
とくに `bookδ` と一致し、和は `F S v + F' S (−l)` 以下。`v ≤ l` の側は、違うページの 2 点の交点
（または背の点）へ向かって `F` が増えないこと（`F_descend`）で `v = l` に帰着する。 -/

section Coord

variable {X ι : Type*} [Fintype ι] [DecidableEq ι] {pg : X → ι} {r y : X → ℝ}

theorem F_sum (S : Finset X) (v : ℝ) :
    F pg r y S v = v + 1 / 2 * ∑ i, ∫ θ in (0 : ℝ)..π, (ex pg r y S v i θ : ℝ) := by
  unfold F
  rw [intervalIntegral.integral_finsetSum fun i _ => (ex_cont S v i).intervalIntegrable _ _]

/-- ページ `i` の点と、`v` 以下の背の点からなる集合の値段。 -/
theorem F_page_le {S T : Finset X} {i : ι} {v : ℝ}
    (h : ∀ x ∈ T, (x ∈ S ∧ pg x = i) ∨ (r x = 0 ∧ y x ≤ v)) :
    F pg r y T v ≤ v + 1 / 2 * ∫ θ in (0 : ℝ)..π, (ex pg r y S v i θ : ℝ) := by
  have key := intMono (sum_cont (pg := pg) (r := r) (y := y) T v)
    (ex_cont (pg := pg) (r := r) (y := y) S v i) fun θ hs => by
      have hsp : ∀ x, r x = 0 → y x ≤ v → r x * cos θ + (y x - v) * sin θ ≤ 0 := by
        intro x h1 h2
        rw [h1]
        linarith [mul_nonneg (sub_nonneg.mpr h2) hs]
      rw [Finset.sum_eq_single i]
      · refine ex_le (NNReal.coe_nonneg _) fun x hx hi => ?_
        rcases h x hx with h1 | h1
        · exact le_ex h1.1 h1.2
        · exact (hsp x h1.1 h1.2).trans (NNReal.coe_nonneg _)
      · intro j _ hj
        refine le_antisymm (ex_le le_rfl fun x hx hx' => ?_) (NNReal.coe_nonneg _)
        rcases h x hx with h1 | h1
        · exact absurd (hx'.symm.trans h1.2) hj
        · exact hsp x h1.1 h1.2
      · intro hi; exact absurd (mem_univ i) hi
  unfold F
  linarith

theorem ex_anti (S : Finset X) {v t : ℝ} (hvt : v ≤ t) (i : ι) {θ : ℝ} (hs : 0 ≤ sin θ) :
    (ex pg r y S t i θ : ℝ) ≤ ex pg r y S v i θ :=
  ex_le (NNReal.coe_nonneg _) fun x hx hi => by
    have := le_ex (pg := pg) (r := r) (y := y) (v := v) (θ := θ) hx hi
    linarith [mul_nonneg (sub_nonneg.mpr hvt) hs]

/-- `x` がまだ見えている方向では、上端を `t − v` 上げるとはみ出しが `(t − v) sin θ` 以上減る。 -/
theorem ex_drop {S : Finset X} {v t : ℝ} (_hvt : v ≤ t) {i : ι} {θ : ℝ} (_hs : 0 ≤ sin θ) {x : X}
    (hx : x ∈ S) (hi : pg x = i) (h : 0 ≤ r x * cos θ + (y x - t) * sin θ) :
    (ex pg r y S t i θ : ℝ) + (t - v) * sin θ ≤ ex pg r y S v i θ := by
  have h1 := le_ex (pg := pg) (r := r) (y := y) (v := v) (θ := θ) hx hi
  have : (ex pg r y S t i θ : ℝ) ≤ ex pg r y S v i θ - (t - v) * sin θ := by
    refine ex_le (by linarith) fun z hz hzi => ?_
    have := le_ex (pg := pg) (r := r) (y := y) (v := v) (θ := θ) hz hzi
    linarith
  linarith

theorem F_shift (S : Finset X) (v : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    F pg r y S (v + ε) ≤ F pg r y S v + ε := by
  have := intMono (sum_cont (pg := pg) (r := r) (y := y) S (v + ε))
    (sum_cont (pg := pg) (r := r) (y := y) S v) fun θ hs =>
      Finset.sum_le_sum fun i _ => ex_anti S (by linarith : v ≤ v + ε) i hs
  unfold F
  linarith

/-- 背の点、または違うページの 2 点を結ぶ測地線が背を横切る高さまでは、上端を上げても `F` は増えない。 -/
theorem F_descend {S : Finset X} {v t : ℝ} (hvt : v ≤ t)
    (h : (∃ a ∈ S, r a = 0 ∧ t ≤ y a) ∨ ∃ a ∈ S, ∃ b ∈ S, pg a ≠ pg b ∧ 0 < r a ∧ 0 < r b ∧
      (r a + r b) * t ≤ r b * y a + r a * y b) : F pg r y S t ≤ F pg r y S v := by
  have hanti : ∀ i, 0 ≤ (∫ θ in (0 : ℝ)..π, (ex pg r y S v i θ : ℝ)) -
      ∫ θ in (0 : ℝ)..π, (ex pg r y S t i θ : ℝ) := fun i =>
    sub_nonneg.mpr (intMono (ex_cont _ _ _) (ex_cont _ _ _) fun θ hs => ex_anti S hvt i hs)
  have hsin : ∫ θ in (0 : ℝ)..π, (0 * cos θ + (t - v) * sin θ) = 2 * (t - v) := int_lin _ _
  suffices hk : 2 * (t - v) ≤ ∑ i, ((∫ θ in (0 : ℝ)..π, (ex pg r y S v i θ : ℝ)) -
      ∫ θ in (0 : ℝ)..π, (ex pg r y S t i θ : ℝ)) by
    rw [Finset.sum_sub_distrib] at hk
    rw [F_sum, F_sum]
    linarith
  rcases h with ⟨a, ha, h0, hta⟩ | ⟨a, ha, b, hb, hab, hra, hrb, hst⟩
  · refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      (∫ θ in (0 : ℝ)..π, (ex pg r y S v i θ : ℝ)) - ∫ θ in (0 : ℝ)..π, (ex pg r y S t i θ : ℝ))
      (fun i _ => hanti i) (mem_univ (pg a)))
    have := intMono (f := fun θ => (ex pg r y S t (pg a) θ : ℝ) + (0 * cos θ + (t - v) * sin θ))
      ((ex_cont _ _ _).add (by fun_prop)) (ex_cont (pg := pg) (r := r) (y := y) S v (pg a))
      fun θ hs => by
        have := ex_drop (pg := pg) (r := r) (y := y) hvt hs ha rfl (by
          rw [h0]; linarith [mul_nonneg (sub_nonneg.mpr hta) hs])
        linarith
    rw [intAdd (ex_cont _ _ _) (by fun_prop), hsin] at this
    linarith
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := {pg a, pg b})
      (Finset.subset_univ _) fun i _ _ => hanti i)
    rw [Finset.sum_pair hab]
    have hc : ∀ u, Continuous fun θ => (ex pg r y S u (pg b) (π - θ) : ℝ) := fun u =>
      (ex_cont S u (pg b)).comp (by fun_prop : Continuous fun θ : ℝ => π - θ)
    rw [← intRefl (fun θ => (ex pg r y S v (pg b) θ : ℝ)),
      ← intRefl (fun θ => (ex pg r y S t (pg b) θ : ℝ))]
    have hc2 : Continuous fun θ =>
        (ex pg r y S t (pg a) θ : ℝ) + ex pg r y S t (pg b) (π - θ) := (ex_cont _ _ _).add (hc t)
    have := intMono (f := fun θ => ((ex pg r y S t (pg a) θ : ℝ) + ex pg r y S t (pg b) (π - θ)) +
        (0 * cos θ + (t - v) * sin θ))
      (g := fun θ => (ex pg r y S v (pg a) θ : ℝ) + ex pg r y S v (pg b) (π - θ))
      (hc2.add (by fun_prop)) ((ex_cont _ _ _).add (hc v))
      fun θ hs => by
        have hs' : 0 ≤ sin (π - θ) := by rwa [sin_pi_sub]
        have a1 := ex_anti (pg := pg) (r := r) (y := y) S hvt (pg a) hs
        have b1 := ex_anti (pg := pg) (r := r) (y := y) S hvt (pg b) hs'
        by_cases hva : 0 ≤ r a * cos θ + (y a - t) * sin θ
        · have := ex_drop (pg := pg) (r := r) (y := y) hvt hs ha rfl hva
          linarith
        · have hvb : 0 ≤ r b * cos (π - θ) + (y b - t) * sin (π - θ) := by
            rw [cos_pi_sub, sin_pi_sub]
            by_contra hn
            rw [not_le] at hva hn
            have e1 := mul_pos_of_neg_of_neg hva (neg_neg_of_pos hrb)
            have e2 := mul_pos_of_neg_of_neg hn (neg_neg_of_pos hra)
            have e3 := mul_nonneg (sub_nonneg.mpr hst) hs
            linarith
          have := ex_drop (pg := pg) (r := r) (y := y) hvt hs' hb rfl hvb
          rw [sin_pi_sub] at this
          linarith
    rw [intAdd hc2 (by fun_prop), hsin, intAdd (ex_cont _ _ _) (hc t),
      intAdd (ex_cont _ _ _) (hc v)] at this
    linarith

end Coord

section BookMax

open PlaneCopy (P meanWidth)

/-- 直線から星の中の 2 本の足への写像（`t ≥ 0` は足 `i`、`t < 0` は足 `j`）。 -/
noncomputable def planeStar (i j : Fin 3) (t : ℝ) : Star (Fin 3) :=
  if h : 0 ≤ t then pt i t h else pt j (-t) (by linarith)

/-- Euclid 平面から、本の中のページ `i, j` の合併への写像。 -/
noncomputable def plane (i j : Fin 3) (p : P) : Book :=
  WithLp.toLp 2 (planeStar i j (p 0), p 1)

theorem planeStar_dist {i j : Fin 3} (hij : i ≠ j) (s t : ℝ) :
    dist (planeStar i j s) (planeStar i j t) = |s - t| := by
  unfold planeStar
  split_ifs with h1 h2 h2
  · rw [dist_pt, if_pos rfl]
  · rw [dist_pt, if_neg hij, abs_of_nonneg (by linarith)]; ring
  · rw [dist_pt, if_neg hij.symm, abs_of_nonpos (by linarith)]; ring
  · rw [dist_pt, if_pos rfl, ← abs_neg]; congr 1; ring

/-- 本の中のどの 2 ページの合併も Euclid 平面に等長。 -/
theorem plane_dist {i j : Fin 3} (hij : i ≠ j) (p q : P) :
    dist (plane i j p) (plane i j q) = dist p q := by
  rw [← Real.sqrt_sq (dist_nonneg (x := plane i j p) (y := plane i j q)), prod_dist_sq,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist (planeStar i j (p 0)) (planeStar i j (q 0)) ^ 2 + dist (p 1) (q 1) ^ 2) = _
  rw [planeStar_dist hij, Real.dist_eq (p 0)]

theorem plane_inj {i j : Fin 3} (hij : i ≠ j) : Function.Injective (plane i j) := by
  intro p q h
  rw [← dist_eq_zero, ← plane_dist hij, h, dist_self]

theorem mem_plane {i j : Fin 3} {x : Book} {k : Fin 3} {a : ℝ} {ha : 0 ≤ a}
    (hx : x.fst = pt k a ha) (h : k = i ∨ k = j ∨ a = 0) : ∃ p, plane i j p = x := by
  have key : ∃ t, planeStar i j t = x.fst := by
    rw [hx]
    by_cases h0 : a = 0
    · subst h0
      exact ⟨0, by rw [planeStar, dif_pos le_rfl]; exact pt_zero _ _⟩
    · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
      rcases h with rfl | rfl | h
      · exact ⟨a, by rw [planeStar, dif_pos ha]⟩
      · refine ⟨-a, ?_⟩
        rw [planeStar, dif_neg (by linarith)]
        simp only [neg_neg]
      · exact absurd h h0
  obtain ⟨t, ht⟩ := key
  refine ⟨!₂[t, x.snd], ?_⟩
  change WithLp.toLp 2 (planeStar i j t, x.snd) = x
  rw [ht]
  rfl

/-- `Shared` の単射による引き戻し。 -/
theorem shared_comp {X Y : Type*} [DecidableEq X] [DecidableEq Y] {d : X → X → ℝ}
    {δ : Finset X → ℝ} (h : Shared d δ) {f : Y → X} (hf : Function.Injective f) :
    Shared (fun a b => d (f a) (f b)) fun S => δ (S.image f) where
  mono S T hST := h.mono _ _ (Finset.image_subset_image hST)
  submod A B hAB := by
    rw [Finset.image_union, Finset.image_inter _ _ hf]
    exact h.submod _ _ (by rw [← Finset.image_inter _ _ hf]; exact hAB.image f)
  two a b hab := by
    rw [Finset.image_insert, Finset.image_singleton]
    exact h.two _ _ (hf.ne hab)
  three a b z h1 h2 h3 := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    exact h.three _ _ _ (hf.ne h1) (hf.ne h2) (hf.ne h3)
  symm a b := h.symm _ _

variable [DecidableEq Book]

/-- 本の中の平面の上では、どの `Shared` も平均の幅（2 点以上）。 -/
theorem shared_plane {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    {i j : Fin 3} (hij : i ≠ j) {T : Finset P} (hT : (T : Set P).Nontrivial) :
    δ (T.image (plane i j)) = meanWidth T := by
  classical
  have h' := shared_comp h (plane_inj hij)
  simp only [plane_dist hij] at h'
  exact PlaneCopy.shared_plane_unique h' hT

variable {pg : Book → Fin 3} {r : Book → ℝ}

/-- 2 つの閉ページの合併に入る集合（2 点以上）では、どの 2 つの `Shared` も一致する。 -/
theorem page_eq {δ δ' : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    (h' : Shared (fun a b : Book => dist a b) δ') (hr : ∀ x, 0 ≤ r x)
    (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x)) {T : Finset Book}
    (hT : (T : Set Book).Nontrivial) {i j : Fin 3} (hij : i ≠ j)
    (hp : ∀ x ∈ T, pg x = i ∨ pg x = j ∨ r x = 0) : δ T = δ' T := by
  obtain ⟨U, -, rfl⟩ := (Finset.subset_set_image_iff (s := Set.univ) (f := plane i j)
    (t := T)).mp fun x hxT => by
      obtain ⟨p, hp⟩ := mem_plane (hx x) (hp x hxT)
      exact ⟨p, trivial, hp⟩
  have hU : (U : Set P).Nontrivial := by
    rw [Finset.coe_image] at hT
    exact Set.nontrivial_of_image _ _ hT
  rw [shared_plane h hij hU, shared_plane h' hij hU]

theorem r_eq_zero (hr : ∀ x, 0 ≤ r x) (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x)) {x : Book}
    {i : Fin 3} (h : x.fst = pt i 0 le_rfl) : r x = 0 := by
  have h1 := dist_pt (pg x) i (r x) 0 (hr _) le_rfl
  rw [← hx, h, dist_self] at h1
  have h2 := hr x
  split_ifs at h1
  · rw [sub_zero, abs_of_nonneg h2] at h1; exact h1.symm
  · linarith

/-- `shared_of_coord` の、座標が本の点ごと（高さにもよってよい）に選ばれている形。 -/
theorem shared_of_coord' (hr : ∀ x, 0 ≤ r x) (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x)) :
    Shared (fun a b : Book => dist a b) (shade pg r fun x => x.snd) := by
  have hd : ∀ a b : Book, dist a b =
      √((if pg a = pg b then |r a - r b| else r a + r b) ^ 2 + (a.snd - b.snd) ^ 2) := by
    intro a b
    rw [← Real.sqrt_sq (dist_nonneg (x := a) (y := b)), prod_dist_sq, hx a, hx b, dist_pt,
      Real.dist_eq, sq_abs]
  refine shared_shade hr (fun s => ?_) (fun a b h => ?_) fun a b h => ?_
  · exact ⟨WithLp.toLp 2 (pt 0 0 le_rfl, s), r_eq_zero hr hx rfl, rfl⟩
  · rw [hd, if_pos h, sq_abs]
  · rw [hd, if_neg h]

/-- 背の 2 点（高さ `l < v`）を足してページごとに貼る。 -/
theorem glue_pages {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    (hr : ∀ x, 0 ≤ r x) (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x)) (S : Finset Book)
    {v l : ℝ} (hlv : l < v) :
    δ S ≤ F pg r (fun x => x.snd) S v + F pg r (fun x => -x.snd) S (-l) := by
  obtain ⟨u, hu⟩ : ∃ u : Book, u = WithLp.toLp 2 (pt 0 0 le_rfl, v) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Book, u' = WithLp.toLp 2 (pt 0 0 le_rfl, l) := ⟨_, rfl⟩
  have yu : u.snd = v := by rw [hu]; rfl
  have yu' : u'.snd = l := by rw [hu']; rfl
  have ru : r u = 0 := r_eq_zero hr hx (i := 0) (by rw [hu]; rfl)
  have ru' : r u' = 0 := r_eq_zero hr hx (i := 0) (by rw [hu']; rfl)
  have hne : u ≠ u' := fun e => by rw [e, yu'] at yu; exact hlv.ne yu
  have hduu : δ {u, u'} = v - l := by
    rw [h.two u u' hne]
    rw [← Real.sqrt_sq (dist_nonneg (x := u) (y := u')), prod_dist_sq, Real.dist_eq, yu, yu', hu, hu']
    simp [Real.sqrt_sq (sub_nonneg.mpr hlv.le)]
  set A : Fin 3 → Finset Book := fun i => S.filter (fun x => pg x = i) ∪ {u, u'} with hA
  have hJ : ∀ i, ({u, u'} : Finset Book) ⊆ A i := fun i => Finset.subset_union_right
  have huA : ∀ i, u ∈ A i := fun i => hJ i (by simp)
  have huA' : ∀ i, u' ∈ A i := fun i => hJ i (by simp)
  -- 各ページの値段
  have hpage : ∀ i, δ (A i) ≤ (v - l)
      + 1 / 2 * (∫ θ in (0 : ℝ)..π, (ex pg r (fun x => x.snd) S v i θ : ℝ))
      + 1 / 2 * ∫ θ in (0 : ℝ)..π, (ex pg r (fun x => -x.snd) S (-l) i θ : ℝ) := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by revert i; decide
    have hm : ∀ x ∈ A i, (x ∈ S ∧ pg x = i) ∨ x = u ∨ x = u' := by
      intro x hxA
      simp only [hA, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hxA
      exact hxA
    rw [page_eq h (shared_of_coord' hr hx) hr hx ⟨u, huA i, u', huA' i, hne⟩ hij fun x hxA => by
      rcases hm x hxA with h1 | rfl | rfl
      exacts [Or.inl h1.2, Or.inr (Or.inr ru), Or.inr (Or.inr ru')], shade_of_mem (huA i)]
    have h1 := (ciInf_le (bdd (pg := pg) (r := r) (y := fun x : Book => x.snd) ⟨u, huA i⟩) v).trans
      (F_page_le (S := S) (i := i) fun x hxA => by
        rcases hm x hxA with h1 | rfl | rfl
        exacts [Or.inl h1, Or.inr ⟨ru, yu.le⟩, Or.inr ⟨ru', by rw [yu']; exact hlv.le⟩])
    have h2 := (ciInf_le (bdd (pg := pg) (r := r) (y := fun x : Book => -x.snd) ⟨u, huA i⟩)
      (-l)).trans (F_page_le (S := S) (i := i) fun x hxA => by
        rcases hm x hxA with h1 | rfl | rfl
        exacts [Or.inl h1, Or.inr ⟨ru, by simp only [yu]; linarith⟩,
          Or.inr ⟨ru', by simp only [yu']; exact le_rfl⟩])
    unfold G
    linarith
  -- 2 回の貼り合わせ
  have s1 := h.submod (A 0) (A 1) ⟨u, Finset.mem_inter.mpr ⟨huA 0, huA 1⟩⟩
  have m1 := h.mono _ _ (Finset.subset_inter (hJ 0) (hJ 1))
  have s2 := h.submod (A 0 ∪ A 1) (A 2)
    ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (huA 0), huA 2⟩⟩
  have m2 := h.mono _ _ (Finset.subset_inter ((hJ 0).trans Finset.subset_union_left) (hJ 2) :
    ({u, u'} : Finset Book) ⊆ (A 0 ∪ A 1) ∩ A 2)
  have m3 := h.mono S (A 0 ∪ A 1 ∪ A 2) fun x hxS => by
    have : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have hmem : x ∈ A (pg x) :=
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, rfl⟩)
    rcases this (pg x) with e | e | e <;> rw [e] at hmem <;> simp only [Finset.mem_union, hmem,
      true_or, or_true]
  have p0 := hpage 0
  have p1 := hpage 1
  have p2 := hpage 2
  rw [hduu] at m1 m2
  rw [F_sum, F_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

/-- 最大性の一般形：座標（背の点のページは任意）から作った値段は、どの `Shared` よりも大きいか等しい。 -/
theorem shared_le_shade {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    (hr : ∀ x, 0 ≤ r x) (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x)) {S : Finset Book}
    (hS : (S : Set Book).Nontrivial) : δ S ≤ shade pg r (fun x => x.snd) S := by
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  rw [Finset.mem_coe] at hx₀
  by_cases hone : ∀ x ∈ S, pg x = pg x₀
  · obtain ⟨j, hij⟩ : ∃ j, pg x₀ ≠ j := by
      have : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
      exact this _
    exact (page_eq h (shared_of_coord' hr hx) hr hx hS hij fun x hxS => Or.inl (hone x hxS)).le
  push Not at hone
  obtain ⟨x₁, hx₁, hpg⟩ := hone
  -- 上端を上げても、下端を下げても値段が増えない境目の高さ `s`
  have key : ∃ s : ℝ,
      (∀ v t, v ≤ t → t ≤ s → F pg r (fun x => x.snd) S t ≤ F pg r (fun x => x.snd) S v) ∧
      ∀ v t, v ≤ t → t ≤ -s → F pg r (fun x => -x.snd) S t ≤ F pg r (fun x => -x.snd) S v := by
    have spine : ∀ a ∈ S, r a = 0 → ∃ s : ℝ,
        (∀ v t, v ≤ t → t ≤ s → F pg r (fun x => x.snd) S t ≤ F pg r (fun x => x.snd) S v) ∧
        ∀ v t, v ≤ t → t ≤ -s →
          F pg r (fun x => -x.snd) S t ≤ F pg r (fun x => -x.snd) S v := fun a ha h0 =>
      ⟨a.snd, fun v t h1 h2 => F_descend h1 (Or.inl ⟨a, ha, h0, h2⟩),
        fun v t h1 h2 => F_descend h1 (Or.inl ⟨a, ha, h0, h2⟩)⟩
    rcases (hr x₁).eq_or_lt with h1 | h1
    · exact spine x₁ hx₁ h1.symm
    rcases (hr x₀).eq_or_lt with h2 | h2
    · exact spine x₀ hx₀ h2.symm
    have hp : 0 < r x₁ + r x₀ := add_pos h1 h2
    refine ⟨(r x₀ * x₁.snd + r x₁ * x₀.snd) / (r x₁ + r x₀), fun v t h3 h4 => ?_,
      fun v t h3 h4 => ?_⟩
    · refine F_descend h3 (Or.inr ⟨x₁, hx₁, x₀, hx₀, hpg, h1, h2, ?_⟩)
      rw [le_div_iff₀ hp] at h4
      linarith
    · refine F_descend h3 (Or.inr ⟨x₁, hx₁, x₀, hx₀, hpg, h1, h2, ?_⟩)
      rw [← neg_div, le_div_iff₀ hp] at h4
      linarith
  obtain ⟨s, hup, hdn⟩ := key
  rw [shade_of_mem hx₀]
  refine le_ciInf_add_ciInf fun v w => ?_
  rcases lt_or_ge (-w) v with hvw | hvw
  · have := glue_pages h hr hx S hvw
    rwa [neg_neg] at this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t := max v (min s (-w)) with ht
    have h1 : F pg r (fun x => x.snd) S t ≤ F pg r (fun x => x.snd) S v := by
      rcases le_total (min s (-w)) v with h1 | h1
      · rw [ht, max_eq_left h1]
      · exact hup v t (le_max_left _ _) (by rw [ht, max_eq_right h1]; exact min_le_left _ _)
    have h2 : F pg r (fun x => -x.snd) S (-t) ≤ F pg r (fun x => -x.snd) S w := by
      have h3 : t ≤ -w := max_le hvw (min_le_right _ _)
      rcases le_total s (-w) with h4 | h4
      · refine hdn w (-t) (by linarith) (neg_le_neg ?_)
        rw [ht, min_eq_left h4]
        exact le_max_right _ _
      · have : t = -w := le_antisymm h3 (by rw [ht, min_eq_right h4]; exact le_max_right _ _)
        rw [this, neg_neg]
    have h3 := glue_pages h hr hx S (v := t + ε) (l := t) (by linarith)
    have h4 := F_shift (pg := pg) (r := r) (y := fun x : Book => x.snd) S t hε.le
    linarith

/-- **最大性**：本の上のどの `Shared` な値段も、2 点以上の有限集合で `bookδ` 以下。
1 点の値は `Shared` から決まらないので除く。 -/
theorem shared_le_bookδ {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    {S : Finset Book} (hS : 2 ≤ S.card) : δ S ≤ bookδ S :=
  shared_le_shade h (fun x => (leg_rad x.fst).1) (fun x => (leg_rad x.fst).2)
    (Finset.one_lt_card_iff_nontrivial.mp hS)

theorem tip_ne {h : ℝ} (hh : 0 < h) {i j : Fin 3} (hij : i ≠ j) : tip h i ≠ tip h j := by
  intro e
  have h1 := dist_tip_fst hh i j
  rw [e, dist_self, if_neg hij] at h1
  linarith

/-- 先端 3 点：どの `Shared` でも `2√2·h` 以下。 -/
theorem shared_tips_le {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ) {k : ℝ}
    (hk : 0 < k) : δ {tip k 0, tip k 1, tip k 2} ≤ 2 * √2 * k := by
  rw [← bookδ_tips hk]
  refine shared_le_bookδ h (Finset.one_lt_card_iff_nontrivial.mpr
    ⟨tip k 0, by simp, tip k 1, by simp, tip_ne hk (by decide)⟩)

/-- 先端 3 点：どの `Shared` でも `2h` 以上。 -/
theorem shared_tips_ge {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ) {k : ℝ}
    (hk : 0 < k) : 2 * k ≤ δ {tip k 0, tip k 1, tip k 2} := by
  have h1 := h.mono {tip k 0, tip k 1} {tip k 0, tip k 1, tip k 2} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto)
  rw [h.two _ _ (tip_ne hk (by decide))] at h1
  have h2 : dist (tip k 0) (tip k 1) = 2 * k := by
    rw [← Real.sqrt_sq (dist_nonneg (x := tip k 0) (y := tip k 1)), prod_dist_sq,
      dist_tip_fst hk, if_neg (by decide)]
    change √((2 * k) ^ 2 + dist (0 : ℝ) 0 ^ 2) = _
    rw [dist_self]
    simp [Real.sqrt_sq (by positivity : 0 ≤ 2 * k)]
  linarith

/-- 先端 3 点の値として `Shared` で実現できる範囲は、ちょうど閉区間 `[2h, 2√2·h]`。 -/
theorem shared_tips_range {k : ℝ} (hk : 0 < k) :
    {t : ℝ | ∃ δ : Finset Book → ℝ, Shared (fun a b : Book => dist a b) δ ∧
      δ {tip k 0, tip k 1, tip k 2} = t} = Set.Icc (2 * k) (2 * √2 * k) := by
  ext t
  constructor
  · rintro ⟨δ, h, rfl⟩
    exact ⟨shared_tips_ge h hk, shared_tips_le h hk⟩
  · intro ht
    rw [← segment_eq_Icc (ht.1.trans ht.2)] at ht
    obtain ⟨a, b, ha, hb, hab, e⟩ := ht
    refine ⟨_, shared_convex shared_bookLow shared_book ha hb hab, ?_⟩
    simp only [bookLow_tips hk, bookδ_tips hk]
    simpa using e

/-- 本の上のどの `Shared` も、1 点の値は 0 以下（近くの点との 2 点の値が距離 ε だから）。 -/
theorem shared_singleton {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    (x : Book) : δ {x} ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, hz⟩ : ∃ z : Book, z = WithLp.toLp 2 (x.fst, x.snd + ε) := ⟨_, rfl⟩
  have hd : dist x z = ε := by
    rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := z)), prod_dist_sq, hz]
    change √(dist x.fst x.fst ^ 2 + dist x.snd (x.snd + ε) ^ 2) = ε
    rw [dist_self, Real.dist_eq]
    simp [abs_of_pos hε, Real.sqrt_sq hε.le]
  have hne : x ≠ z := fun e => by rw [← e, dist_self] at hd; linarith
  have h1 := h.mono {x} {x, z} (by simp)
  rw [h.two x z hne] at h1
  linarith

/-- **ページの選び方からの独立**：本の点の座標（ページ `pg`、距離 `r`）をどう選んでも
（違いが出るのは背の点のページだけ。背の点ごとに別々に選んでよい）、値段は `bookδ` と一致する。 -/
theorem shade_eq_bookδ (hr : ∀ x, 0 ≤ r x) (hx : ∀ x : Book, x.fst = pt (pg x) (r x) (hr x))
    (S : Finset Book) : shade pg r (fun x => x.snd) S = bookδ S := by
  have h := shared_of_coord' hr hx
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · simp [bookδ, shade]
  obtain ⟨x, rfl⟩ | hS := hne.exists_eq_singleton_or_nontrivial
  · rw [le_antisymm (shared_singleton h x) (shade_nonneg _),
      le_antisymm (shared_singleton shared_book x) (shade_nonneg _)]
  · exact le_antisymm (shared_le_bookδ h (Finset.one_lt_card_iff_nontrivial.mpr hS))
      (shared_le_shade shared_book hr hx hS)

/-- **2 ページの中では平均の幅**：ページ `i, j` の合併（Euclid 平面に等長、`plane_dist`）の中の
どの有限集合でも `bookδ` は平均の幅。 -/
theorem bookδ_plane {i j : Fin 3} (hij : i ≠ j) (T : Finset P) :
    bookδ (T.image (plane i j)) = meanWidth T := by
  classical
  rcases Finset.eq_empty_or_nonempty T with rfl | hne
  · simp [bookδ, shade, PlaneCopy.meanWidth, PlaneCopy.width]
  obtain ⟨x, rfl⟩ | hT := hne.exists_eq_singleton_or_nontrivial
  · rw [Finset.image_singleton, le_antisymm (shared_singleton shared_book _) (shade_nonneg _)]
    have := PlaneCopy.meanWidth_pair x x
    rw [dist_self, Finset.pair_eq_singleton] at this
    exact this.symm
  · exact shared_plane shared_book hij hT

/-- 2 ページの合併に入る集合は、上の `plane` の像として書ける。 -/
theorem exists_plane_image {i j : Fin 3} {S : Finset Book}
    (hS : ∀ x ∈ S, leg x.fst = i ∨ leg x.fst = j ∨ rad x.fst = 0) :
    ∃ T : Finset P, T.image (plane i j) = S := by
  obtain ⟨U, -, hU⟩ := (Finset.subset_set_image_iff (s := Set.univ) (f := plane i j)
    (t := S)).mp fun x hxS => by
      obtain ⟨p, hp⟩ := mem_plane (leg_rad x.fst).2 (hS x hxS)
      exact ⟨p, trivial, hp⟩
  exact ⟨U, hU⟩

/-- 最大性の、1 点と空集合も含めた形（`shared_singleton` による）。 -/
theorem shared_le_bookδ_all {δ : Finset Book → ℝ} (h : Shared (fun a b : Book => dist a b) δ)
    (S : Finset Book) : δ S ≤ bookδ S := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hne
  · have h1 := h.mono ∅ {WithLp.toLp 2 (pt 0 0 le_rfl, 0)} (Finset.empty_subset _)
    have h2 := shared_singleton h (WithLp.toLp 2 (pt 0 0 le_rfl, 0))
    have h3 : bookδ ∅ = 0 := by simp [bookδ, shade]
    linarith
  obtain ⟨x, rfl⟩ | hS := hne.exists_eq_singleton_or_nontrivial
  · exact (shared_singleton h x).trans (shade_nonneg _)
  · exact shared_le_bookδ h (Finset.one_lt_card_iff_nontrivial.mpr hS)

end BookMax

end DIMENTION.BookShared
