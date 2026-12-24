import Mathlib

/-!
# PlaneLower：(c) の下界の側（ℝ²、ユークリッド、K = √5/2）

README の (ix)(c) の問い：d 個の頂点の並べ方の族 F で、長さ Δ 以下・総和 0 のどの割り当てにも
途中までの和の長さがすべて KΔ 以下になる並べ方が F の中にある、というもの。その族の大きさの下界を、
ℝ²・ユークリッドの長さ・K = √5/2 で示す。

筋（1 次元の `FewOrdersLower` と同じ型の数え上げを、重みつきにしたもの）：
* `walkWt_bound`：有限状態の優解の補題（一般形）。G 上で v ≥ m > 0、P v ≤ λ v なら、
  長さ n で G に留まる歩みの総重みは m·W_n(x) ≤ λ^n·v(x)。`FewOrdersLower.N_bound` の一般化。
* 証明書（`cert_check`、`decide +kernel` で 37 状態すべてを整数で検査）：
  座標を 3 倍して整数点で書く。状態は |p|² ≤ 11（= 半径 √5/2 の円盤に入る (1/3)ℤ² の点、
  `card_states` で 37 個）。一歩は (±3,0),(0,±3) が各 227/1000、(±2,±2) が各 14/1000、
  (±2,0),(0,±2) が各 9/1000（実際の長さは 1、2√2/3、2/3。`step_sq_le` で |s|² ≤ 9）。
  優解 v は (|x|,|y|) の表 `vtab`（v(0) = 10000、min v = 1938）。Σ_s c_s v(x+s) ≤ 492·v(x)、
  つまり λ = 123/250 = 0.492 < 1/2（実際の比の最大は ≈ 0.49193）。
* `return_lower`：対称な一歩の分布で長さ 2m の歩みが原点に戻る確率は 1/(6m+1)² 以上
  （P(S_{2m}=0) = Σ_x P(S_m=x)²、Cauchy–Schwarz）。多項係数の評価（型の数え上げ）の代わりに、
  総和 0 の割り当て全体に一歩の分布の積の重みを置く形にした。
* `cover_sum`：一つの並べ方が良いとする割り当ての重みは W_d(0) で、並べ替えで重みは変わらない
  （`reindex_perm`）。よって P(総和 0) ≤ |F|·W_d(0)。
* `plane_family_lower`（`Covers`、長さを二乗で書いた形）と `plane_family_lowerE`
  （`CoversE`、`EuclideanSpace ℝ (Fin 2)` のノルム）：
  1938 ≤ 10000·(6m+1)²·|F|·(123/250)^(2m)、すなわち |F| ≥ 0.1938·(250/123)^d/(3d+1)²、
  底 250/123 ≈ 2.0325。
* `plane_two_pow_lt`、`plane_two_pow_ltE`：d = 2m ≥ 1200 なら |F| > 2^d
  （`numeric_tail`。この評価式で成り立つ最小の偶数 d は 1108 だが、定理は 1200 から）。

既知との照合：転送行列の優解（Perron–Frobenius の上からの評価）と、戻り確率の
Cauchy–Schwarz による下界は標準的な論法。ここでは自分の言葉で証明した。証明書の数値は
CPU の小さな計算（固有値の最小化と有理化）で作り直したもので、前回の報告の数値とは別。

原典にない限定（必ず読むこと）：
* 長さはユークリッドの長さに限る（`Covers` は a.1² + a.2² で、`CoversE` は
  `EuclideanSpace ℝ (Fin 2)` のノルムで書く）。他のノルムでは何も言っていない。
* 次元は 2（ℝ²）、K = √5/2 ちょうど（`Covers` の 5/4·Δ²）。他の K・他の次元は扱っていない。
* d は偶数（d = m + m）。奇数の d は扱っていない。2^d を超えるのは d ≥ 1200 の偶数で示した。
* 割り当ては (Δ/3)ℤ² の 12 種の一歩だけを使う（下界には十分だが、最悪の割り当てではない）。
* K = √5/2 が ℝ² のユークリッドの Steinitz 定数であること（Banaszczyk 1987）は解釈にだけ使い、
  証明には使っていない。ここでの定理は「K = √5/2 で被覆する族」についての主張で、
  そのような族が存在するかどうかは述べていない。
-/

namespace DIMENTION.PlaneLower

open Finset

section General

variable {β : Type*} [AddCommMonoid β]

/-- 出発点 x から、途中までの和がすべて G に入る。 -/
def OK (G : β → Prop) (x : β) (l : List β) : Prop := ∀ t : ℕ, G (x + (l.take t).sum)

lemma ok_cons (G : β → Prop) (x b : β) (l : List β) :
    OK G x (b :: l) ↔ G x ∧ OK G (x + b) l := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun t => ?_⟩
    simpa [List.take_succ_cons, List.sum_cons, add_assoc] using h (t + 1)
  · rintro ⟨h0, h⟩ t
    cases t with
    | zero => simpa using h0
    | succ t => simpa [List.take_succ_cons, List.sum_cons, add_assoc] using h t

lemma ok_nil (G : β → Prop) (x : β) : OK G x [] ↔ G x := by simp [OK]

variable {T : Type*} [Fintype T]

open Classical in
/-- 長さ n で x から出て G に留まる歩みの総重み（一歩 s の重み w s、歩みの重みは積）。 -/
noncomputable def walkWt (G : β → Prop) (emb : T → β) (w : T → ℝ) (n : ℕ) (x : β) : ℝ :=
  ∑ f : Fin n → T, if OK G x (List.ofFn fun i => emb (f i)) then ∏ i, w (f i) else 0

lemma walkWt_zero (G : β → Prop) (emb : T → β) (w : T → ℝ) (x : β) [Decidable (G x)] :
    walkWt G emb w 0 x = if G x then 1 else 0 := by
  classical
  unfold walkWt
  simp [ok_nil]

lemma walkWt_succ (G : β → Prop) (emb : T → β) (w : T → ℝ) (n : ℕ) (x : β)
    [Decidable (G x)] :
    walkWt G emb w (n + 1) x = if G x then ∑ s, w s * walkWt G emb w n (x + emb s) else 0 := by
  classical
  unfold walkWt
  rw [← (Fin.consEquiv (fun _ => T)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ok_cons,
    Fin.prod_univ_succ]
  by_cases hx : G x
  · simp only [hx, true_and, if_true, Finset.mul_sum, mul_ite, mul_zero]
  · simp [hx]

lemma walkWt_out (G : β → Prop) (emb : T → β) (w : T → ℝ) (n : ℕ) (x : β) (hx : ¬ G x) :
    walkWt G emb w n x = 0 := by
  classical
  cases n with
  | zero => rw [walkWt_zero]; simp [hx]
  | succ n => rw [walkWt_succ]; simp [hx]

/-- **優解の補題（有限状態、一般形）**：G の上で v ≥ m > 0、かつ
Σ_s [x+s ∈ G] w(s)·v(x+s) ≤ λ·v(x) なら、長さ n で G に留まる歩みの総重みは
m·W_n(x) ≤ λ^n·v(x)。`FewOrdersLower.N_bound` の一般化。 -/
theorem walkWt_bound (G : β → Prop) [DecidablePred G] (emb : T → β) (w : T → ℝ)
    (hw : ∀ s, 0 ≤ w s) (v : β → ℝ) (m lam : ℝ) (hlam : 0 ≤ lam)
    (hv : ∀ x, G x → m ≤ v x)
    (hsup : ∀ x, G x → ∑ s, (if G (x + emb s) then w s * v (x + emb s) else 0) ≤ lam * v x) :
    ∀ n x, G x → m * walkWt G emb w n x ≤ lam ^ n * v x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [walkWt_zero, if_pos hx]; simpa using hv x hx
  | succ n ih =>
    intro x hx
    rw [walkWt_succ, if_pos hx, Finset.mul_sum]
    calc ∑ s, m * (w s * walkWt G emb w n (x + emb s))
        ≤ ∑ s, lam ^ n * (if G (x + emb s) then w s * v (x + emb s) else 0) := by
          apply sum_le_sum; intro s _
          by_cases hs : G (x + emb s)
          · rw [if_pos hs]
            have := ih _ hs
            calc m * (w s * walkWt G emb w n (x + emb s))
                = w s * (m * walkWt G emb w n (x + emb s)) := by ring
              _ ≤ w s * (lam ^ n * v (x + emb s)) := mul_le_mul_of_nonneg_left this (hw s)
              _ = lam ^ n * (w s * v (x + emb s)) := by ring
          · rw [if_neg hs, walkWt_out G emb w n _ hs]; simp
      _ = lam ^ n * ∑ s, (if G (x + emb s) then w s * v (x + emb s) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ lam ^ n * (lam * v x) := mul_le_mul_of_nonneg_left (hsup x hx) (pow_nonneg hlam _)
      _ = lam ^ (n + 1) * v x := by ring

end General

section Return

variable {T : Type*} [Fintype T]

lemma sum_prod_eq_one (w : T → ℝ) (hw1 : ∑ s, w s = 1) (n : ℕ) :
    ∑ f : Fin n → T, ∏ i, w (f i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) s => w s)]
  simp [hw1]

omit [Fintype T] in
lemma abs_fst_sum_le (emb : T → ℤ × ℤ) (R : ℕ) (hR : ∀ s, |(emb s).1| ≤ R ∧ |(emb s).2| ≤ R)
    (m : ℕ) (g : Fin m → T) :
    |(∑ i, emb (g i)).1| ≤ (m * R : ℕ) ∧ |(∑ i, emb (g i)).2| ≤ (m * R : ℕ) := by
  rw [Prod.fst_sum, Prod.snd_sum]
  constructor
  · calc |∑ i, (emb (g i)).1| ≤ ∑ i, |(emb (g i)).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (R : ℤ) := sum_le_sum fun i _ => (hR _).1
      _ = (m * R : ℕ) := by simp
  · calc |∑ i, (emb (g i)).2| ≤ ∑ i, |(emb (g i)).2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (R : ℤ) := sum_le_sum fun i _ => (hR _).2
      _ = (m * R : ℕ) := by simp

/-- **戻り確率の下界**：一歩の分布が原点について対称（ν で s ↦ −s、重みは不変）で、
各座標が R 以下なら、長さ 2m の歩みが原点に戻る確率は 1/(2mR+1)² 以上。
証明は P(S_{2m} = 0) = Σ_x P(S_m = x)² ≥ 1/#箱（Cauchy–Schwarz）。 -/
theorem return_lower (emb : T → ℤ × ℤ) (w : T → ℝ)
    (hw1 : ∑ s, w s = 1) (ν : T ≃ T) (hν : ∀ s, emb (ν s) = - emb s)
    (hνw : ∀ s, w (ν s) = w s) (R : ℕ) (hR : ∀ s, |(emb s).1| ≤ R ∧ |(emb s).2| ≤ R)
    (m : ℕ) :
    1 ≤ ((2 * m * R + 1 : ℕ) : ℝ) ^ 2 *
      ∑ f : Fin (m + m) → T, if ∑ i, emb (f i) = 0 then ∏ i, w (f i) else 0 := by
  classical
  set W : (Fin m → T) → ℝ := fun g => ∏ i, w (g i) with hW
  set S : (Fin m → T) → ℤ × ℤ := fun g => ∑ i, emb (g i) with hS
  set p : ℤ × ℤ → ℝ := fun x => ∑ g, if S g = x then W g else 0 with hp
  -- 1. 前半と後半に分ける
  have e1 : (∑ f : Fin (m + m) → T, if ∑ i, emb (f i) = 0 then ∏ i, w (f i) else 0) =
      ∑ g, W g * p (- S g) := by
    rw [← (Fin.appendEquiv m m).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro g _
    rw [hp, Finset.mul_sum]
    apply sum_congr rfl; intro h _
    simp only [Fin.appendEquiv_apply, Fin.sum_univ_add, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right]
    have : (S g + S h = 0) ↔ S h = - S g := by
      constructor
      · intro e; exact eq_neg_of_add_eq_zero_right e
      · intro e; rw [e, add_neg_cancel]
    simp only [hS, hW] at this ⊢
    rw [if_congr this rfl rfl, mul_ite, mul_zero]
  -- 2. 対称性 p(−y) = p(y)
  have hsym : ∀ y, p (- y) = p y := by
    intro y
    simp only [hp]
    rw [← (Equiv.arrowCongr (Equiv.refl (Fin m)) ν).sum_comp]
    apply sum_congr rfl; intro g _
    have hSg : S ((Equiv.arrowCongr (Equiv.refl (Fin m)) ν) g) = - S g := by
      simp [hS, hν, Finset.sum_neg_distrib]
    have hWg : W ((Equiv.arrowCongr (Equiv.refl (Fin m)) ν) g) = W g := by
      simp [hW, hνw]
    rw [hSg, hWg]
    simp only [neg_inj]
  -- 3. 箱
  set B : Finset ℤ := Finset.Icc (-((m * R : ℕ) : ℤ)) ((m * R : ℕ) : ℤ) with hB
  set X : Finset (ℤ × ℤ) := B ×ˢ B with hX
  have hmaps : ∀ g ∈ (univ : Finset (Fin m → T)), S g ∈ X := by
    intro g _
    obtain ⟨h1, h2⟩ := abs_fst_sum_le emb R hR m g
    rw [hX, mem_product, hB, mem_Icc, mem_Icc]
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hfib : ∀ F : (Fin m → T) → ℝ, ∑ g, F g = ∑ x ∈ X, ∑ g, if S g = x then F g else 0 := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl; intro x _
    rw [Finset.sum_filter]
  have hpx : ∀ x, p x = ∑ g, if S g = x then W g else 0 := fun x => rfl
  have e2 : ∑ g, W g * p (- S g) = ∑ x ∈ X, p x ^ 2 := by
    simp_rw [hsym]
    rw [hfib]
    apply sum_congr rfl; intro x _
    rw [hpx x, sq, Finset.sum_mul]
    apply sum_congr rfl; intro g _
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  have e3 : ∑ x ∈ X, p x = 1 := by
    have := hfib W
    rw [sum_prod_eq_one w hw1 m] at this
    rw [this]
  have hcard : (X.card : ℝ) = ((2 * m * R + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hX, card_product, hB, Int.card_Icc]
    have : (((m * R : ℕ) : ℤ) + 1 - -((m * R : ℕ) : ℤ)) = ((2 * m * R + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := X) (f := p)
  rw [e3, hcard] at cs
  rw [e1, e2]
  simpa using cs

end Return

section Certificate

/-- 一歩（座標を 3 倍した整数点）。実際の一歩は Δ/3 倍。 -/
def stepV : Fin 12 → ℤ × ℤ :=
  ![(3, 0), (-3, 0), (0, 3), (0, -3), (2, 2), (-2, -2), (2, -2), (-2, 2),
    (2, 0), (-2, 0), (0, 2), (0, -2)]

/-- 一歩の重み ×1000。 -/
def cnt : Fin 12 → ℕ := ![227, 227, 227, 227, 14, 14, 14, 14, 9, 9, 9, 9]

/-- 一歩の確率。 -/
noncomputable def wt (s : Fin 12) : ℝ := (cnt s : ℝ) / 1000

/-- s ↦ −s の添字。 -/
def negIdx : Fin 12 → Fin 12 := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]

/-- s ↦ −s。 -/
def negE : Fin 12 ≃ Fin 12 where
  toFun := negIdx
  invFun := negIdx
  left_inv := by decide
  right_inv := by decide

/-- 状態：|p|² ≤ 11（3 倍した座標。半径 √5/2 の円盤の (1/3)ℤ² の点、37 個）。 -/
def inDisk (p : ℤ × ℤ) : Prop := p.1 ^ 2 + p.2 ^ 2 ≤ 11

instance : DecidablePred inDisk := fun p => by unfold inDisk; infer_instance

/-- 優解 v の値（|x|, |y| の小さい方・大きい方で決まる）。 -/
def vtab : ℕ → ℕ → ℤ
  | 0, 0 => 10000
  | 0, 1 => 3426
  | 0, 2 => 2084
  | 0, 3 => 4995
  | 1, 1 => 5697
  | 1, 2 => 5575
  | 1, 3 => 1938
  | 2, 2 => 5506
  | _, _ => 0

/-- 優解 v（整数値）。 -/
def vZ (p : ℤ × ℤ) : ℤ := vtab (min p.1.natAbs p.2.natAbs) (max p.1.natAbs p.2.natAbs)

/-- 優解の不等式の左辺 ×1000。 -/
def Qv (x : ℤ × ℤ) : ℤ :=
  ∑ s : Fin 12, if inDisk (x + stepV s) then (cnt s : ℤ) * vZ (x + stepV s) else 0

/-- **証明書の検査**：37 状態すべてで Σ_s c_s v(x+s) ≤ 492·v(x)、かつ v ≥ 1938。 -/
theorem cert_check : ∀ a ∈ Finset.Icc (-3 : ℤ) 3, ∀ b ∈ Finset.Icc (-3 : ℤ) 3,
    inDisk (a, b) → Qv (a, b) ≤ 492 * vZ (a, b) ∧ 1938 ≤ vZ (a, b) := by
  decide +kernel

theorem card_states : ((Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).filter inDisk).card = 37 := by
  decide +kernel

theorem step_sq_le : ∀ s, (stepV s).1 ^ 2 + (stepV s).2 ^ 2 ≤ 9 := by decide

theorem step_neg : ∀ s, stepV (negE s) = - stepV s := by decide

theorem cnt_neg : ∀ s, cnt (negE s) = cnt s := by decide

theorem step_abs : ∀ s, |(stepV s).1| ≤ (3 : ℕ) ∧ |(stepV s).2| ≤ (3 : ℕ) := by decide

lemma inDisk_box {x : ℤ × ℤ} (hx : inDisk x) :
    x.1 ∈ Finset.Icc (-3 : ℤ) 3 ∧ x.2 ∈ Finset.Icc (-3 : ℤ) 3 := by
  unfold inDisk at hx
  simp only [Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

lemma wt_sum : ∑ s, wt s = 1 := by
  simp [wt, Fin.sum_univ_succ, cnt]; norm_num

/-- 実数値の優解。 -/
noncomputable def vR (p : ℤ × ℤ) : ℝ := (vZ p : ℝ)

lemma vR_ge {x : ℤ × ℤ} (hx : inDisk x) : (1938 : ℝ) ≤ vR x := by
  obtain ⟨h1, h2⟩ := inDisk_box hx
  have := (cert_check x.1 h1 x.2 h2 hx).2
  unfold vR; exact_mod_cast this

/-- **具体的な優解の不等式**：P v ≤ (123/250)·v、λ = 0.492 < 1/2。 -/
lemma vR_super {x : ℤ × ℤ} (hx : inDisk x) :
    ∑ s, (if inDisk (x + stepV s) then wt s * vR (x + stepV s) else 0) ≤ 123 / 250 * vR x := by
  obtain ⟨h1, h2⟩ := inDisk_box hx
  have hc := (cert_check x.1 h1 x.2 h2 hx).1
  have hcR : ((Qv x : ℤ) : ℝ) ≤ 492 * (vZ x : ℝ) := by exact_mod_cast hc
  have e : ∑ s, (if inDisk (x + stepV s) then wt s * vR (x + stepV s) else 0) =
      ((Qv x : ℤ) : ℝ) / 1000 := by
    unfold Qv
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro s _
    split_ifs <;> simp [wt, vR]; ring
  rw [e]; unfold vR; linarith

theorem walk_bound_disk (n : ℕ) :
    1938 * walkWt inDisk stepV wt n 0 ≤ (123 / 250) ^ n * 10000 := by
  have h := walkWt_bound inDisk stepV wt (fun s => by unfold wt; positivity) vR 1938 (123 / 250)
    (by norm_num) (fun x hx => vR_ge hx) (fun x hx => vR_super hx) n 0 (by decide)
  have : vR 0 = 10000 := by unfold vR; norm_num [vZ, vtab]
  rwa [this] at h

end Certificate

section Main

/-- 実平面への埋め込み（整数点を Δ/3 倍）。 -/
noncomputable def ι (Δ : ℝ) : ℤ × ℤ →+ ℝ × ℝ where
  toFun p := (Δ / 3 * p.1, Δ / 3 * p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp <;> ring

lemma ι_sq (Δ : ℝ) (p : ℤ × ℤ) :
    (ι Δ p).1 ^ 2 + (ι Δ p).2 ^ 2 = (Δ / 3) ^ 2 * (((p.1 ^ 2 + p.2 ^ 2 : ℤ)) : ℝ) := by
  simp [ι]; ring

/-- 被覆の仮定（ℝ²、長さは二乗で書く）。 -/
def Covers (m : ℕ) (Δ : ℝ) (F : Finset (Equiv.Perm (Fin (m + m)))) : Prop :=
  ∀ a : Fin (m + m) → ℝ × ℝ, (∀ v, (a v).1 ^ 2 + (a v).2 ^ 2 ≤ Δ ^ 2) →
    ∑ v, a v = 0 → ∃ σ ∈ F, ∀ t : ℕ,
      (((List.ofFn fun i => a (σ i)).take t).sum).1 ^ 2 +
        (((List.ofFn fun i => a (σ i)).take t).sum).2 ^ 2 ≤ 5 / 4 * Δ ^ 2

lemma cover_point (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) (F : Finset (Equiv.Perm (Fin (m + m))))
    (hcov : Covers m Δ F) (f : Fin (m + m) → Fin 12) (hS : ∑ i, stepV (f i) = 0) :
    ∃ σ ∈ F, OK inDisk 0 (List.ofFn fun i => stepV (f (σ i))) := by
  obtain ⟨σ, hσ, ht⟩ := hcov (fun v => ι Δ (stepV (f v)))
    (by
      intro v
      rw [ι_sq]
      have h9 : (((stepV (f v)).1 ^ 2 + (stepV (f v)).2 ^ 2 : ℤ) : ℝ) ≤ 9 := by
        exact_mod_cast step_sq_le (f v)
      nlinarith [sq_nonneg (Δ / 3)])
    (by rw [← map_sum, hS, map_zero])
  refine ⟨σ, hσ, fun t => ?_⟩
  have h := ht t
  have el : (List.ofFn fun i => ι Δ (stepV (f (σ i)))) =
      (List.ofFn fun i => stepV (f (σ i))).map (ι Δ) := by rw [List.map_ofFn]; rfl
  rw [el, ← List.map_take, ← map_list_sum (ι Δ), ι_sq] at h
  set P := ((List.ofFn fun i => stepV (f (σ i))).take t).sum
  have hP : (((P.1 ^ 2 + P.2 ^ 2 : ℤ)) : ℝ) < 12 := by
    have : (0 : ℝ) < (Δ / 3) ^ 2 := by positivity
    nlinarith
  have : P.1 ^ 2 + P.2 ^ 2 < 12 := by exact_mod_cast hP
  show inDisk (0 + P)
  rw [zero_add]; unfold inDisk; omega

open Classical in
lemma reindex_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∑ f : Fin n → Fin 12, if OK inDisk 0 (List.ofFn fun i => stepV (f (σ i)))
      then ∏ i, wt (f i) else 0) = walkWt inDisk stepV wt n 0 := by
  let e : (Fin n → Fin 12) ≃ (Fin n → Fin 12) :=
    { toFun := fun f => f ∘ σ, invFun := fun f => f ∘ σ.symm,
      left_inv := fun f => by funext i; simp,
      right_inv := fun f => by funext i; simp }
  unfold walkWt
  conv_rhs => rw [← e.sum_comp]
  apply sum_congr rfl; intro f _
  have hp : ∏ i, wt ((e f) i) = ∏ i, wt (f i) := Equiv.prod_comp σ (fun i => wt (f i))
  rw [hp]; rfl

lemma walkWt_nonneg (n : ℕ) : 0 ≤ walkWt inDisk stepV wt n 0 := by
  classical
  unfold walkWt
  exact sum_nonneg fun f _ => by
    split_ifs
    · exact prod_nonneg fun i _ => by unfold wt; positivity
    · exact le_refl 0

open Classical in
lemma cover_sum (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) (F : Finset (Equiv.Perm (Fin (m + m))))
    (hcov : Covers m Δ F) :
    (∑ f : Fin (m + m) → Fin 12, if ∑ i, stepV (f i) = 0 then ∏ i, wt (f i) else 0) ≤
      F.card * walkWt inDisk stepV wt (m + m) 0 := by
  have hW0 : ∀ f : Fin (m + m) → Fin 12, 0 ≤ ∏ i, wt (f i) :=
    fun f => prod_nonneg fun i _ => by unfold wt; positivity
  have step1 : (∑ f : Fin (m + m) → Fin 12, if ∑ i, stepV (f i) = 0 then ∏ i, wt (f i) else 0)
      ≤ ∑ f : Fin (m + m) → Fin 12, ∑ σ ∈ F,
        (if OK inDisk 0 (List.ofFn fun i => stepV (f (σ i))) then ∏ i, wt (f i) else 0) := by
    apply sum_le_sum; intro f _
    by_cases hS : ∑ i, stepV (f i) = 0
    · rw [if_pos hS]
      obtain ⟨σ, hσ, hok⟩ := cover_point m Δ hΔ F hcov f hS
      have hle := single_le_sum (s := F) (f := fun σ => if OK inDisk 0
          (List.ofFn fun i => stepV (f (σ i))) then ∏ i, wt (f i) else 0)
        (fun σ _ => by split_ifs; exact hW0 f; exact le_refl 0) hσ
      simp only [if_pos hok] at hle
      exact hle
    · rw [if_neg hS]
      exact sum_nonneg fun σ _ => by split_ifs; exact hW0 f; exact le_refl 0
  refine step1.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [reindex_perm, sum_const, nsmul_eq_mul]

/-- **主定理（ℝ²、ユークリッド、K = √5/2）**：d = 2m 個の頂点の並べ方の族 F が、
長さ Δ 以下・総和 0 のどの割り当てにも「途中までの和の長さがすべて (√5/2)Δ 以下」の
並べ方を含むなら（`Covers`）、1938 ≤ 10000·(6m+1)²·|F|·(123/250)^(2m)。
すなわち |F| ≥ 0.1938·(250/123)^d/(3d+1)²、底 250/123 ≈ 2.0325。 -/
theorem plane_family_lower (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (m + m)))) (hcov : Covers m Δ F) :
    1938 ≤ 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (123 / 250) ^ (m + m) := by
  classical
  have hret := return_lower stepV wt wt_sum negE step_neg
    (fun s => by unfold wt; rw [cnt_neg]) 3 step_abs m
  have h63 : (2 * m * 3 + 1 : ℕ) = 6 * m + 1 := by ring
  rw [h63] at hret
  have hcovW := cover_sum m Δ hΔ F hcov
  have hb := walk_bound_disk (m + m)
  have hF : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ ((6 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hW := walkWt_nonneg (m + m)
  set P0 := ∑ f : Fin (m + m) → Fin 12, if ∑ i, stepV (f i) = 0 then ∏ i, wt (f i) else 0
  set Wd := walkWt inDisk stepV wt (m + m) 0
  calc (1938 : ℝ) ≤ 1938 * (((6 * m + 1 : ℕ) : ℝ) ^ 2 * P0) := by linarith
    _ ≤ 1938 * (((6 * m + 1 : ℕ) : ℝ) ^ 2 * (F.card * Wd)) := by gcongr
    _ = ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (1938 * Wd) := by ring
    _ ≤ ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * ((123 / 250) ^ (m + m) * 10000) := by gcongr
    _ = 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (123 / 250) ^ (m + m) := by ring

set_option exponentiation.threshold 2000 in
/-- 数値の補題：m ≥ 600 なら 10000·(6m+1)²·(123/125)^(2m) < 1938。 -/
lemma numeric_tail (m : ℕ) (hm : 600 ≤ m) :
    10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * ((123 / 125 : ℝ) ^ 2) ^ m < 1938 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : (10000 * (6 * 600 + 1) ^ 2 * 15129 ^ 600 : ℕ) < 1938 * 15625 ^ 600 := by norm_num
    have e : ((123 / 125 : ℝ) ^ 2) ^ 600 = (15129 : ℝ) ^ 600 / 15625 ^ 600 := by
      rw [← div_pow]; norm_num
    rw [e, mul_div_assoc', div_lt_iff₀ (by positivity)]
    exact_mod_cast h
  | succ n hn ih =>
    have hn' : (600 : ℝ) ≤ n := by exact_mod_cast hn
    have hr : (0 : ℝ) ≤ ((123 / 125 : ℝ) ^ 2) ^ n := by positivity
    have key : ((6 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * (123 / 125 : ℝ) ^ 2 ≤
        ((6 * n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc 10000 * ((6 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * ((123 / 125 : ℝ) ^ 2) ^ (n + 1)
        = 10000 * (((6 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * (123 / 125 : ℝ) ^ 2) *
            ((123 / 125 : ℝ) ^ 2) ^ n := by ring
      _ ≤ 10000 * ((6 * n + 1 : ℕ) : ℝ) ^ 2 * ((123 / 125 : ℝ) ^ 2) ^ n := by gcongr
      _ < 1938 := ih

/-- **系（2^d を超える）**：d = 2m ≥ 1200 なら、上の被覆をもつ族は 2^d 個より多い。 -/
theorem plane_two_pow_lt (m : ℕ) (hm : 600 ≤ m) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (m + m))))
    (hcov : Covers m Δ F) :
    2 ^ (m + m) < F.card := by
  have h := plane_family_lower m Δ hΔ F hcov
  by_contra hle
  push Not at hle
  have hle' : (F.card : ℝ) ≤ 2 ^ (m + m) := by exact_mod_cast hle
  have hn := numeric_tail m hm
  have e : (2 : ℝ) ^ (m + m) * (123 / 250) ^ (m + m) = ((123 / 125 : ℝ) ^ 2) ^ m := by
    rw [← mul_pow, ← two_mul, pow_mul]; norm_num
  have hC : (0 : ℝ) ≤ 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hl : (0 : ℝ) ≤ (123 / 250) ^ (m + m) := by positivity
  have : 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (123 / 250) ^ (m + m) ≤
      10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * ((123 / 125 : ℝ) ^ 2) ^ m := by
    rw [← e]
    calc 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (123 / 250) ^ (m + m)
        = 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * (F.card * (123 / 250) ^ (m + m)) := by ring
      _ ≤ 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * (2 ^ (m + m) * (123 / 250) ^ (m + m)) := by
          gcongr
  linarith

end Main

section Euclid

/-- ℝ × ℝ からユークリッド平面 `EuclideanSpace ℝ (Fin 2)` への加法写像。 -/
noncomputable def toE : ℝ × ℝ →+ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp

lemma toE_norm_sq (p : ℝ × ℝ) : ‖toE p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [toE]

/-- 被覆の仮定（ユークリッドのノルム、K = √5/2）。 -/
def CoversE (m : ℕ) (Δ : ℝ) (F : Finset (Equiv.Perm (Fin (m + m)))) : Prop :=
  ∀ a : Fin (m + m) → EuclideanSpace ℝ (Fin 2), (∀ v, ‖a v‖ ≤ Δ) → ∑ v, a v = 0 →
    ∃ σ ∈ F, ∀ t : ℕ, ‖((List.ofFn fun i => a (σ i)).take t).sum‖ ≤ √5 / 2 * Δ

lemma covers_of_coversE (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) (F : Finset (Equiv.Perm (Fin (m + m))))
    (h : CoversE m Δ F) : Covers m Δ F := by
  intro a ha hs
  obtain ⟨σ, hσ, ht⟩ := h (fun v => toE (a v))
    (by
      intro v
      have e := toE_norm_sq (a v)
      have h1 := ha v
      nlinarith [norm_nonneg (toE (a v))])
    (by rw [← map_sum, hs, map_zero])
  refine ⟨σ, hσ, fun t => ?_⟩
  have h := ht t
  have el : (List.ofFn fun i => toE (a (σ i))) = (List.ofFn fun i => a (σ i)).map toE := by
    rw [List.map_ofFn]; rfl
  rw [el, ← List.map_take, ← map_list_sum toE] at h
  rw [← toE_norm_sq]
  calc ‖toE ((List.ofFn fun i => a (σ i)).take t).sum‖ ^ 2 ≤ (√5 / 2 * Δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 5 / 4 * Δ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- 主定理のユークリッド版：|F| ≥ 0.1938·(250/123)^d/(3d+1)²（d = 2m、K = √5/2）。 -/
theorem plane_family_lowerE (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (m + m)))) (hcov : CoversE m Δ F) :
    1938 ≤ 10000 * ((6 * m + 1 : ℕ) : ℝ) ^ 2 * F.card * (123 / 250) ^ (m + m) :=
  plane_family_lower m Δ hΔ F (covers_of_coversE m Δ hΔ F hcov)

/-- 系のユークリッド版：d = 2m ≥ 1200 なら、K = √5/2 の被覆をもつ族は 2^d 個より多い。 -/
theorem plane_two_pow_ltE (m : ℕ) (hm : 600 ≤ m) (Δ : ℝ) (hΔ : 0 < Δ)
    (F : Finset (Equiv.Perm (Fin (m + m)))) (hcov : CoversE m Δ F) :
    2 ^ (m + m) < F.card :=
  plane_two_pow_lt m hm Δ hΔ F (covers_of_coversE m Δ hΔ F hcov)

end Euclid

end DIMENTION.PlaneLower
