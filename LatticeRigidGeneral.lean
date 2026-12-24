import Mathlib

/-!
# 格子の剛性（一般の次元）

どの 2 点にも中点不等式を満たす点がある距離空間に格子 `ι → ℤ` を写し、単位正方形の面 1 枚ずつと、
格子直線の長さ 2 までの線分だけが Euclid の距離を持つと仮定する。
このとき格子のすべての距離が Euclid の値になる（`lattice_rigid_general`）。

証明は、値の異なる座標の個数 `(supp p q).card` と、差の絶対値の和 `nrm1 p q` についての
二重の強い帰納法。道具は中点不等式と四点不等式だけ。
-/

namespace DIMENTION.LatticeRigidGeneral

open Finset Function

/-- 中点不等式を満たす点（`DIMENTION/LatticeRigid.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`DIMENTION/LatticeRigid.lean` の `HasMid` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`DIMENTION/LatticeRigid.lean` の `isMid_unique` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 四点不等式（`DIMENTION/LatticeRigid.lean` の `quad_of_mid` の写し）。 -/
theorem quad_of_mid {X : Type*} [MetricSpace X] (hX : HasMid X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  obtain ⟨m, hm⟩ := hX A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 距離がちょうど半分ずつの点は中点不等式を満たす
（`DIMENTION/LatticeRigid.lean` の `isMid_of_half` の写し）。 -/
theorem isMid_of_half {X : Type*} [MetricSpace X] (hX : HasMid X) {m x y : X}
    (h1 : dist m x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m y ^ 2 = dist x y ^ 2 / 4) :
    IsMid m x y := by
  obtain ⟨m₀, h₀⟩ := hX x y
  exact isMid_unique m₀ m x y h₀ h1 h2 ▸ h₀

section
variable {ι : Type*} [Fintype ι]

/-- 座標の差の二乗和。 -/
def e2 (p q : ι → ℤ) : ℝ := ∑ i, ((q i - p i : ℤ) : ℝ) ^ 2

/-- 座標の差の絶対値の和。 -/
def nrm1 (p q : ι → ℤ) : ℕ := ∑ i, (q i - p i).natAbs

/-- 値の異なる座標の集合。 -/
def supp (p q : ι → ℤ) : Finset ι := univ.filter (fun i => p i ≠ q i)

/-- 同じ単位正方形の頂点どうし、または同じ格子直線で 2 以内の点どうし。 -/
def Loc (p q : ι → ℤ) : Prop :=
  ((supp p q).card ≤ 2 ∧ ∀ i, |q i - p i| ≤ 1) ∨
    ((supp p q).card ≤ 1 ∧ ∀ i, |q i - p i| ≤ 2)

theorem card_supp (p q : ι → ℤ) : (supp p q).card = ∑ i, if p i ≠ q i then 1 else 0 :=
  Finset.card_filter _ _

theorem card_supp_self (p : ι → ℤ) : (supp p p).card = 0 := by simp [supp]

theorem e2_self (p : ι → ℤ) : e2 p p = 0 := by simp [e2]

variable [DecidableEq ι]

/-! ## 座標を 1 つか 2 つ取り替えたときの和の変化 -/

theorem sum_change {M : Type*} [AddCommMonoid M] (g g' : ι → M) (e : ι)
    (h : ∀ l, l ≠ e → g' l = g l) : ∑ l, g' l + g e = ∑ l, g l + g' e := by
  rw [← add_sum_erase univ g (mem_univ e), ← add_sum_erase univ g' (mem_univ e),
    sum_congr rfl (fun l hl => h l (ne_of_mem_erase hl))]
  ac_rfl

theorem sum_change2 {M : Type*} [AddCommMonoid M] (g g' : ι → M) {i j : ι} (hij : i ≠ j)
    (h : ∀ l, l ≠ i → l ≠ j → g' l = g l) :
    ∑ l, g' l + (g i + g j) = ∑ l, g l + (g' i + g' j) := by
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  rw [← add_sum_erase univ g (mem_univ i), ← add_sum_erase univ g' (mem_univ i),
    ← add_sum_erase _ g hj, ← add_sum_erase _ g' hj,
    sum_congr rfl (fun l hl => h l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl))]
  ac_rfl

theorem e2_upd (p q : ι → ℤ) (e : ι) (v w : ℤ) :
    e2 (update p e v) (update q e w) + ((q e : ℝ) - p e) ^ 2 = e2 p q + ((w : ℝ) - v) ^ 2 := by
  have := sum_change (fun l => ((q l - p l : ℤ) : ℝ) ^ 2)
    (fun l => ((update q e w l - update p e v l : ℤ) : ℝ) ^ 2) e
    (fun l hl => by simp [hl])
  simpa [e2] using this

theorem nrm1_upd (p q : ι → ℤ) (e : ι) (v w : ℤ) :
    nrm1 (update p e v) (update q e w) + (q e - p e).natAbs = nrm1 p q + (w - v).natAbs := by
  have := sum_change (fun l => (q l - p l).natAbs)
    (fun l => (update q e w l - update p e v l).natAbs) e (fun l hl => by simp [hl])
  simpa [nrm1] using this

theorem card_upd (p q : ι → ℤ) (e : ι) (v w : ℤ) :
    (supp (update p e v) (update q e w)).card + (if p e ≠ q e then 1 else 0)
      = (supp p q).card + (if v ≠ w then 1 else 0) := by
  have := sum_change (fun l => if p l ≠ q l then 1 else 0)
    (fun l => if update p e v l ≠ update q e w l then 1 else 0) e (fun l hl => by simp [hl])
  simp only [update_self] at this
  rw [card_supp, card_supp]
  exact this

/-- 座標 `i, j` を `v, w` に取り替えた点。 -/
def upd2 (p : ι → ℤ) (i j : ι) (v w : ℤ) : ι → ℤ := update (update p i v) j w

omit [Fintype ι] in
theorem upd2_i (p : ι → ℤ) {i j : ι} (hij : i ≠ j) (v w : ℤ) : upd2 p i j v w i = v := by
  simp [upd2, hij]

omit [Fintype ι] in
theorem upd2_j (p : ι → ℤ) (i j : ι) (v w : ℤ) : upd2 p i j v w j = w := by
  simp [upd2]

omit [Fintype ι] in
theorem upd2_ne (p : ι → ℤ) {i j l : ι} (v w : ℤ) (hi : l ≠ i) (hj : l ≠ j) :
    upd2 p i j v w l = p l := by
  simp [upd2, hi, hj]

omit [Fintype ι] in
theorem upd2_eq (p : ι → ℤ) (i j : ι) : upd2 p i j (p i) (p j) = p := by
  simp [upd2]

theorem e2_upd2 (p q : ι → ℤ) {i j : ι} (hij : i ≠ j) (v w v' w' : ℤ) :
    e2 (upd2 p i j v w) (upd2 q i j v' w') + (((q i : ℝ) - p i) ^ 2 + ((q j : ℝ) - p j) ^ 2)
      = e2 p q + (((v' : ℝ) - v) ^ 2 + ((w' : ℝ) - w) ^ 2) := by
  have := sum_change2 (fun l => ((q l - p l : ℤ) : ℝ) ^ 2)
    (fun l => ((upd2 q i j v' w' l - upd2 p i j v w l : ℤ) : ℝ) ^ 2) hij
    (fun l hi hj => by simp only [upd2_ne _ _ _ hi hj])
  simp only [upd2_i _ hij, upd2_j] at this
  push_cast at this
  simpa [e2] using this

theorem card_upd2 (p q : ι → ℤ) {i j : ι} (hij : i ≠ j) (v w v' w' : ℤ) :
    (supp (upd2 p i j v w) (upd2 q i j v' w')).card
        + ((if p i ≠ q i then 1 else 0) + (if p j ≠ q j then 1 else 0))
      = (supp p q).card + ((if v ≠ v' then 1 else 0) + (if w ≠ w' then 1 else 0)) := by
  have := sum_change2 (fun l => if p l ≠ q l then 1 else 0)
    (fun l => if upd2 p i j v w l ≠ upd2 q i j v' w' l then 1 else 0) hij
    (fun l hi hj => by simp only [upd2_ne _ _ _ hi hj])
  simp only [upd2_i _ hij, upd2_j] at this
  rw [card_supp, card_supp]
  exact this

/-! ## 帰納法の各段 -/

variable {X : Type*} [MetricSpace X] {f : (ι → ℤ) → X}

/-- 同じ格子直線の上で 2 以内の点どうしの距離。 -/
theorem line_dist (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (q : ι → ℤ) (e : ι) (v w : ℤ) (h : |w - v| ≤ 2) :
    dist (f (update q e v)) (f (update q e w)) ^ 2 = ((w : ℝ) - v) ^ 2 := by
  rw [hloc]
  · have := e2_upd q q e v w
    rw [e2_self] at this
    linarith
  · refine Or.inr ⟨?_, fun l => ?_⟩
    · have := card_upd q q e v w
      rw [card_supp_self] at this
      split_ifs at this <;> omega
    · by_cases hl : l = e
      · subst hl; simpa using h
      · simp [hl]

/-- 同じ単位正方形の頂点どうしの距離。 -/
theorem face_dist (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (p : ι → ℤ) {i j : ι} (hij : i ≠ j) (v w : ℤ) (hv : |v - p i| ≤ 1) (hw : |w - p j| ≤ 1) :
    dist (f p) (f (upd2 p i j v w)) ^ 2 = ((v : ℝ) - p i) ^ 2 + ((w : ℝ) - p j) ^ 2 := by
  rw [hloc]
  · have := e2_upd2 p p hij (p i) (p j) v w
    rw [e2_self, upd2_eq] at this
    linarith
  · refine Or.inl ⟨?_, fun l => ?_⟩
    · have := card_upd2 p p hij (p i) (p j) v w
      rw [card_supp_self, upd2_eq] at this
      split_ifs at this <;> omega
    · by_cases hi : l = i
      · subst hi; rwa [upd2_i _ hij]
      · by_cases hj : l = j
        · subst hj; rwa [upd2_j]
        · simp [upd2_ne _ _ _ hi hj]

/-- 格子直線の上の中点を使う下界：`c, c + d, c + 2d` が座標 `e` に並ぶ。 -/
theorem mid_line (hX : HasMid X) (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (p q : ι → ℤ) (e : ι) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    2 * dist (f p) (f (update q e (q e - d))) ^ 2 + 2 ≤
      dist (f p) (f q) ^ 2 + dist (f p) (f (update q e (q e - 2 * d))) ^ 2 := by
  have h1 := line_dist hloc q e (q e - d) (q e) (by rcases hd with rfl | rfl <;> simp)
  have h2 := line_dist hloc q e (q e - d) (q e - 2 * d)
    (by rcases hd with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith)
  have h3 := line_dist hloc q e (q e) (q e - 2 * d)
    (by rcases hd with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith)
  rw [update_eq_self] at h1 h3
  have hd2 : (d : ℝ) ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  push_cast at h1 h2 h3
  have h := isMid_of_half hX (m := f (update q e (q e - d))) (x := f q)
    (y := f (update q e (q e - 2 * d))) (by linarith) (by linarith) (f p)
  linarith

/-- (A) 差の絶対値が 2 以上の座標があるとき。 -/
theorem step_long (hX : HasMid X) (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (p q : ι → ℤ) (e : ι) (d : ℤ) (hd : d = 1 ∧ 2 ≤ q e - p e ∨ d = -1 ∧ q e - p e ≤ -2)
    (ih : ∀ p' q', (supp p' q').card ≤ (supp p q).card → nrm1 p' q' < nrm1 p q →
      dist (f p') (f q') ^ 2 = e2 p' q') :
    dist (f p) (f q) ^ 2 = e2 p q := by
  have hne : p e ≠ q e := by omega
  have hd1 : d = 1 ∨ d = -1 := by omega
  have hd2 : (d : ℝ) ^ 2 = 1 := by rcases hd1 with rfl | rfl <;> norm_num
  -- 座標 e の差が縮む組はすべて帰納法の範囲
  have key : ∀ v w : ℤ, (w - v).natAbs < (q e - p e).natAbs →
      dist (f (update p e v)) (f (update q e w)) ^ 2
        = e2 p q + ((w : ℝ) - v) ^ 2 - ((q e : ℝ) - p e) ^ 2 := by
    intro v w hvw
    have hN := nrm1_upd p q e v w
    have hk := card_upd p q e v w
    rw [if_pos hne] at hk
    rw [ih _ _ (by split_ifs at hk <;> omega) (by omega)]
    linarith [e2_upd p q e v w]
  have a1 := key (p e) (q e - d) (by omega)
  have a2 := key (p e) (q e - 2 * d) (by omega)
  have a3 := key (p e + d) (q e) (by omega)
  have a4 := key (p e + d) (q e - d) (by omega)
  rw [update_eq_self] at a1 a2 a3
  have l1 := line_dist hloc p e (p e) (p e + d) (by rcases hd1 with rfl | rfl <;> simp)
  have l2 := line_dist hloc q e (q e) (q e - d) (by rcases hd1 with rfl | rfl <;> simp)
  rw [update_eq_self] at l1 l2
  have lo := mid_line hX hloc p q e d hd1
  have up := quad_of_mid hX (f p) (f (update p e (p e + d))) (f q) (f (update q e (q e - d)))
  rw [dist_comm (f (update q e (q e - d))) (f p)] at up
  push_cast at a1 a2 a3 a4 l1 l2
  apply le_antisymm <;> nlinarith

/-- (B) の上界：全座標の差が 1 以下で、異なる座標が 3 つ以上のとき。 -/
theorem step_unit_le (hX : HasMid X) (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (p q : ι → ℤ) (hk : 3 ≤ (supp p q).card) (h1 : ∀ l, |q l - p l| ≤ 1)
    (ih : ∀ p' q', (supp p' q').card < (supp p q).card → dist (f p') (f q') ^ 2 = e2 p' q') :
    dist (f p) (f q) ^ 2 ≤ e2 p q := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < (supp p q).card by omega)
  have hi : p i ≠ q i := by simpa [supp] using hi
  have hj : p j ≠ q j := by simpa [supp] using hj
  have bi := abs_le.1 (h1 i)
  have bj := abs_le.1 (h1 j)
  have si : ((q i : ℝ) - p i) ^ 2 = 1 := by
    have : q i - p i = 1 ∨ q i - p i = -1 := by omega
    rcases this with h | h <;> · have h' := congrArg (Int.cast : ℤ → ℝ) h
                                 push_cast at h'; rw [h']; norm_num
  have sj : ((q j : ℝ) - p j) ^ 2 = 1 := by
    have : q j - p j = 1 ∨ q j - p j = -1 := by omega
    rcases this with h | h <;> · have h' := congrArg (Int.cast : ℤ → ℝ) h
                                 push_cast at h'; rw [h']; norm_num
  have ps := face_dist hloc p hij (q i) (2 * p j - q j) (h1 i) (by rw [abs_le]; omega)
  have pt := face_dist hloc p hij (2 * p i - q i) (q j) (by rw [abs_le]; omega) (h1 j)
  have st : dist (f (upd2 p i j (q i) (2 * p j - q j)))
      (f (upd2 p i j (2 * p i - q i) (q j))) ^ 2 = 8 := by
    have hc := card_upd2 p p hij (q i) (2 * p j - q j) (2 * p i - q i) (q j)
    have he := e2_upd2 p p hij (q i) (2 * p j - q j) (2 * p i - q i) (q j)
    rw [card_supp_self] at hc
    rw [e2_self] at he
    rw [ih _ _ (by split_ifs at hc <;> omega)]
    push_cast at he
    linarith
  have sq : dist (f (upd2 p i j (q i) (2 * p j - q j))) (f q) ^ 2 = e2 p q + 2 := by
    have hc := card_upd2 p q hij (q i) (2 * p j - q j) (q i) (q j)
    have he := e2_upd2 p q hij (q i) (2 * p j - q j) (q i) (q j)
    rw [upd2_eq] at hc he
    rw [if_pos hi, if_pos hj, if_neg (by simp)] at hc
    rw [ih _ _ (by split_ifs at hc <;> omega)]
    push_cast at he
    linarith
  have tq : dist (f (upd2 p i j (2 * p i - q i) (q j))) (f q) ^ 2 = e2 p q + 2 := by
    have hc := card_upd2 p q hij (2 * p i - q i) (q j) (q i) (q j)
    have he := e2_upd2 p q hij (2 * p i - q i) (q j) (q i) (q j)
    rw [upd2_eq] at hc he
    rw [if_pos hi, if_pos hj, if_neg (show ¬ q j ≠ q j by simp)] at hc
    rw [ih _ _ (by split_ifs at hc <;> omega)]
    push_cast at he
    linarith
  push_cast at ps pt
  have h := isMid_of_half hX (m := f p) (by rw [st]; linarith) (by rw [st]; linarith) (f q)
  rw [st, dist_comm (f q) (f p), dist_comm (f q), dist_comm (f q), sq, tq] at h
  linarith

/-- (B) 全座標の差が 1 以下で、異なる座標が 3 つ以上のとき。 -/
theorem step_unit (hX : HasMid X) (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q)
    (p q : ι → ℤ) (hk : 3 ≤ (supp p q).card) (h1 : ∀ l, |q l - p l| ≤ 1)
    (ih : ∀ p' q', (supp p' q').card < (supp p q).card → dist (f p') (f q') ^ 2 = e2 p' q') :
    dist (f p) (f q) ^ 2 = e2 p q := by
  refine le_antisymm (step_unit_le hX hloc p q hk h1 ih) ?_
  obtain ⟨e, he⟩ := card_pos.1 (show 0 < (supp p q).card by omega)
  have he : p e ≠ q e := by simpa [supp] using he
  have be := abs_le.1 (h1 e)
  obtain ⟨d, hd⟩ : ∃ d, d = q e - p e := ⟨_, rfl⟩
  have hd1 : d = 1 ∨ d = -1 := by omega
  have hd2 : ((q e : ℝ) - p e) ^ 2 = 1 := by
    have h' := congrArg (Int.cast : ℤ → ℝ) hd
    push_cast at h'
    rw [← h']
    rcases hd1 with rfl | rfl <;> norm_num
  have lo := mid_line hX hloc p q e d hd1
  have m1 : dist (f p) (f (update q e (q e - d))) ^ 2 = e2 p q - 1 := by
    have hc := card_upd p q e (p e) (q e - d)
    have hE := e2_upd p q e (p e) (q e - d)
    rw [update_eq_self] at hc hE
    rw [if_pos he, if_neg (by omega)] at hc
    rw [ih _ _ (by omega)]
    rw [hd] at hE ⊢
    push_cast at hE
    linarith
  have m2 : dist (f p) (f (update q e (q e - 2 * d))) ^ 2 ≤ e2 p q := by
    have hc := card_upd p q e (p e) (q e - 2 * d)
    have hE := e2_upd p q e (p e) (q e - 2 * d)
    rw [update_eq_self] at hc hE
    rw [if_pos he, if_pos (by omega)] at hc
    have := step_unit_le hX hloc p (update q e (q e - 2 * d)) (by omega)
      (fun l => by
        by_cases hl : l = e
        · subst hl; rw [update_self, abs_le]; omega
        · rw [update_of_ne hl]; exact h1 l)
      (fun p' q' h => ih p' q' (by omega))
    refine this.trans ?_
    rw [hd] at hE ⊢
    push_cast at hE
    linarith
  linarith

/-- どの次元でも、2 次元の面が 1 枚ずつ Euclid で、格子の直線がまっすぐなら、格子全体が Euclid。 -/
theorem lattice_rigid_general {X : Type*} [MetricSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) → X)
    (hloc : ∀ p q, Loc p q → dist (f p) (f q) ^ 2 = e2 p q) :
    ∀ p q, dist (f p) (f q) ^ 2 = e2 p q := by
  suffices H : ∀ k n : ℕ, ∀ p q : ι → ℤ, (supp p q).card = k → nrm1 p q = n →
      dist (f p) (f q) ^ 2 = e2 p q from fun p q => H _ _ p q rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro p q hk hn
      by_cases h1 : ∀ l, |q l - p l| ≤ 1
      · by_cases h2 : (supp p q).card ≤ 2
        · exact hloc p q (Or.inl ⟨h2, h1⟩)
        · exact step_unit hX hloc p q (by omega) h1
            (fun p' q' h => ihk _ (hk ▸ h) _ p' q' rfl rfl)
      · push Not at h1
        obtain ⟨e, he⟩ := h1
        have hd : ∃ d : ℤ, d = 1 ∧ 2 ≤ q e - p e ∨ d = -1 ∧ q e - p e ≤ -2 := by
          rcases lt_abs.1 he with h | h
          · exact ⟨1, Or.inl ⟨rfl, by omega⟩⟩
          · exact ⟨-1, Or.inr ⟨rfl, by omega⟩⟩
        obtain ⟨d, hd⟩ := hd
        refine step_long hX hloc p q e d hd (fun p' q' hc hN => ?_)
        rcases hc.lt_or_eq with h | h
        · exact ihk _ (hk ▸ h) _ p' q' rfl rfl
        · exact ihn _ (hn ▸ hN) p' q' (h.trans hk) rfl

end

/-! ## `lattice_rigid_general` の仮定が同時に成り立つことの証人 -/

/-- 内積空間では実際の中点が中点不等式を満たす
（`DIMENTION/LatticeRigid.lean` の `inner_hasMid` の写し）。 -/
theorem inner_hasMid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : HasMid E := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), fun z => ?_⟩
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (z - x) - (z - y) = y - x := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  nlinarith [h]

variable {ι : Type*} [Fintype ι]

/-- 格子点を Euclid 空間の同じ座標の点に送る写像。 -/
noncomputable def embG (p : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (p i : ℝ))

/-- `embG` の像の距離の二乗は座標の差の二乗和。 -/
theorem embG_dist (p q : ι → ℤ) : dist (embG p) (embG q) ^ 2 = e2 p q := by
  rw [dist_comm, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [embG, e2, Real.dist_eq, sq_abs]

/-- `lattice_rigid_general` の仮定は、Euclid 空間と `embG` で同時に成り立つ。 -/
theorem embG_witness : HasMid (EuclideanSpace ℝ ι) ∧
    ∀ p q : ι → ℤ, Loc p q → dist (embG p) (embG q) ^ 2 = e2 p q :=
  ⟨inner_hasMid _, fun p q _ => embG_dist p q⟩

end DIMENTION.LatticeRigidGeneral
