import Mathlib

/-!
# 2×2×2 の塊の格子点の剛性

どの 2 点にも中点不等式を満たす点がある距離空間（CAT(0) 空間など）に 27 個の格子点を写し、
単位正方形の面 1 枚ずつと、長さ 2 の格子の線分だけが Euclid の距離を持つと仮定する。
このとき 27 点のすべての距離が Euclid の値になる（`block_rigid`）。

証明の道具は中点不等式と四点不等式だけ。座標の置換と反転で組を標準形 `canon` に移し、
標準形の代表ごとに距離を決める。
-/

namespace DIMENTION.LatticeRigid

/-- 中点不等式を満たす点（`DIMENTION/CubeRigid.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 格子点（座標 0, 1, 2。中心は (1,1,1)）。 -/
abbrev P := Fin 3 × Fin 3 × Fin 3

/-- 座標の差の二乗和（整数値）。 -/
def e2Z (p q : P) : ℤ :=
  ((p.1 : ℕ) - (q.1 : ℕ) : ℤ) ^ 2 + ((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ) ^ 2
    + ((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ) ^ 2

/-- 座標の差の二乗和（実数値）。 -/
def e2 (p q : P) : ℝ := (e2Z p q : ℝ)

/-- 同じ単位正方形の面の頂点どうし、または同じ格子直線の上の点どうし：
ある座標が等しく、かつ（全座標の差の絶対値が 1 以下、または 2 つの座標が等しい）。 -/
def Local (p q : P) : Prop :=
  (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) ∧
  ((|((p.1 : ℕ) - (q.1 : ℕ) : ℤ)| ≤ 1 ∧ |((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ)| ≤ 1 ∧
      |((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ)| ≤ 1) ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
    (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2))

instance (p q : P) : Decidable (Local p q) := by unfold Local; infer_instance

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

section
variable {X : Type*} [MetricSpace X]

/-- 四点不等式（`DIMENTION/CubeDiagonal.lean` の `quad_of_mid` の写し）。 -/
theorem quad_of_mid (hX : HasMid X) (A B C D : X) :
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

/-- 距離がちょうど半分ずつの点は中点不等式を満たす。 -/
theorem isMid_of_half (hX : HasMid X) {m x y : X}
    (h1 : dist m x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m y ^ 2 = dist x y ^ 2 / 4) :
    IsMid m x y := by
  obtain ⟨m₀, h₀⟩ := hX x y
  exact isMid_unique m₀ m x y h₀ h1 h2 ▸ h₀

/-! ## 対称性 -/

/-- 主張の仮定：`Local` な組の距離が Euclid の値。 -/
def Good (f : P → X) : Prop := ∀ p q : P, Local p q → dist (f p) (f q) ^ 2 = e2 p q

variable (X) in
/-- 仮定を満たすどの写像でも、`p, q` の距離が Euclid の値になる。 -/
def Q (p q : P) : Prop := ∀ f : P → X, Good f → dist (f p) (f q) ^ 2 = e2 p q

/-- 格子の対称変換（対合）。 -/
structure IsSym (g : P → P) : Prop where
  invol : ∀ p, g (g p) = p
  e2Z_eq : ∀ p q, e2Z (g p) (g q) = e2Z p q
  loc : ∀ p q, Local p q → Local (g p) (g q)

/-- 座標 1 の反転。 -/
def r1 (p : P) : P := (p.1.rev, p.2.1, p.2.2)
/-- 座標 2 の反転。 -/
def r2 (p : P) : P := (p.1, p.2.1.rev, p.2.2)
/-- 座標 3 の反転。 -/
def r3 (p : P) : P := (p.1, p.2.1, p.2.2.rev)
/-- 座標 1, 2 の交換。 -/
def s12 (p : P) : P := (p.2.1, p.1, p.2.2)
/-- 座標 2, 3 の交換。 -/
def s23 (p : P) : P := (p.1, p.2.2, p.2.1)

set_option maxRecDepth 100000 in
theorem sym_r1 : IsSym r1 := ⟨by decide, by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem sym_r2 : IsSym r2 := ⟨by decide, by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem sym_r3 : IsSym r3 := ⟨by decide, by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem sym_s12 : IsSym s12 := ⟨by decide, by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem sym_s23 : IsSym s23 := ⟨by decide, by decide, by decide⟩

theorem Q.of_sym {g : P → P} (hg : IsSym g) {p q : P} (h : Q X (g p) (g q)) : Q X p q := by
  intro f hf
  have h' := h (f ∘ g) (fun a b hab => by
    have := hf (g a) (g b) (hg.loc a b hab)
    simpa [e2, hg.e2Z_eq] using this)
  simpa [hg.invol, e2, hg.e2Z_eq] using h'

theorem Q.symm {p q : P} (h : Q X q p) : Q X p q := by
  intro f hf
  rw [dist_comm, h f hf]
  simp only [e2, e2Z]
  push_cast
  ring

theorem Q.of_local {p q : P} (h : Local p q) : Q X p q := fun _ hf => hf p q h

theorem Q.val {p q : P} (h : Q X p q) {f : P → X} (hf : Good f) (n : ℕ)
    (hn : e2Z p q = n) : dist (f p) (f q) ^ 2 = n := by
  rw [h f hf, e2, hn]
  norm_cast

/-- 条件つきで対称変換を両方の点に施す。 -/
def stp (c : P × P → Bool) (g : P → P) (t : P × P) : P × P :=
  if c t then (g t.1, g t.2) else t

theorem Q.of_stp {c : P × P → Bool} {g : P → P} (hg : IsSym g) {t : P × P}
    (h : Q X (stp c g t).1 (stp c g t).2) : Q X t.1 t.2 := by
  unfold stp at h
  split at h
  · exact Q.of_sym hg h
  · exact h

/-- 1 つの座標の値の組の番号。 -/
def code (a b : Fin 3) : ℕ := 3 * a.val + b.val
/-- 反転する組か。 -/
def flip (a b : Fin 3) : Bool := decide (2 < a.val + b.val) || decide (code a b = 6)

/-- 各座標を反転でそろえる。 -/
def revs (t : P × P) : P × P :=
  stp (fun t => flip t.1.2.2 t.2.2.2) r3 <| stp (fun t => flip t.1.2.1 t.2.2.1) r2 <|
    stp (fun t => flip t.1.1 t.2.1) r1 t
/-- 座標 1, 2 を番号順にする。 -/
def srt12 : P × P → P × P :=
  stp (fun t => decide (code t.1.2.1 t.2.2.1 < code t.1.1 t.2.1)) s12
/-- 座標 2, 3 を番号順にする。 -/
def srt23 : P × P → P × P :=
  stp (fun t => decide (code t.1.2.2 t.2.2.2 < code t.1.2.1 t.2.2.1)) s23
/-- 反転と並べ替え。 -/
def nrm (t : P × P) : P × P := srt12 (srt23 (srt12 (revs t)))
/-- 番号が `k` の座標の個数。 -/
def cnt (k : ℕ) (t : P × P) : ℕ :=
  (if code t.1.1 t.2.1 = k then 1 else 0) + (if code t.1.2.1 t.2.2.1 = k then 1 else 0)
    + (if code t.1.2.2 t.2.2.2 = k then 1 else 0)
/-- 2 点の組の標準形。 -/
def canon (t : P × P) : P × P :=
  if cnt 1 (nrm t) < cnt 3 (nrm t) then nrm ((nrm t).2, (nrm t).1) else nrm t

theorem Q.of_revs {t : P × P} (h : Q X (revs t).1 (revs t).2) : Q X t.1 t.2 := by
  unfold revs at h
  exact Q.of_stp sym_r1 (Q.of_stp sym_r2 (Q.of_stp sym_r3 h))

theorem Q.of_srt12 {t : P × P} (h : Q X (srt12 t).1 (srt12 t).2) : Q X t.1 t.2 := by
  unfold srt12 at h
  exact Q.of_stp sym_s12 h

theorem Q.of_srt23 {t : P × P} (h : Q X (srt23 t).1 (srt23 t).2) : Q X t.1 t.2 := by
  unfold srt23 at h
  exact Q.of_stp sym_s23 h

theorem Q.of_nrm {t : P × P} (h : Q X (nrm t).1 (nrm t).2) : Q X t.1 t.2 := by
  unfold nrm at h
  exact Q.of_revs (Q.of_srt12 (Q.of_srt23 (Q.of_srt12 h)))

seal nrm cnt in
theorem Q.of_canon' {t : P × P} (h : Q X (canon t).1 (canon t).2) : Q X t.1 t.2 := by
  have key : ∀ u : P × P,
      Q X (if cnt 1 u < cnt 3 u then nrm (u.2, u.1) else u).1
        (if cnt 1 u < cnt 3 u then nrm (u.2, u.1) else u).2 → Q X u.1 u.2 := by
    intro u hu
    by_cases hc : cnt 1 u < cnt 3 u
    · simp only [if_pos hc] at hu
      have h2 := Q.of_nrm hu
      exact Q.symm h2
    · simp only [if_neg hc] at hu
      exact hu
  unfold canon at h
  exact Q.of_nrm (key (nrm t) h)

theorem Q.of_canon {p q a b : P} (e : canon (p, q) = (a, b)) (h : Q X a b) : Q X p q := by
  apply Q.of_canon' (t := (p, q))
  rw [e]
  exact h

/-! ## 代表ごとの距離の決定（各定理の `h1, h2, …` が使う不等式） -/

/-- 型 (0, 0, 0)–(0, 1, 2)：二乗 5。 -/
theorem rep01 (hX : HasMid X) : Q X (0, 0, 0) (0, 1, 2) := by
  intro f hf
  have d2 : dist (f (0, 0, 1)) (f (0, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (0, 1, 2)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 1, 2))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d5 : dist (f (0, 1, 2)) (f (0, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 2)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (0, 1, 1)) (f (0, 0, 0)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d7 : dist (f (0, 0, 1)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 0, 1)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (0, 1, 2)) (f (0, 0, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 2)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d10 : dist (f (0, 0, 0)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (0, 1, 2)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (0, 1, 2)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (0, 1, 2)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 2)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (0, 1, 2)) (f (0, 1, 1))
  have h2 := isMid_of_half hX (m := f (0, 0, 1)) (x := f (0, 0, 0)) (y := f (0, 0, 2))
    (by linarith) (by linarith) (f (0, 1, 2))
  have he : e2 (0, 0, 0) (0, 1, 2) = 5 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 1)–(1, 2, 1)：二乗 5。 -/
theorem rep02 (hX : HasMid X) : Q X (0, 0, 1) (1, 2, 1) := by
  intro f hf
  have d2 : dist (f (0, 1, 1)) (f (1, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (1, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d3 : dist (f (0, 0, 1)) (f (0, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 1, 1)) (f (1, 2, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (1, 2, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d5 : dist (f (1, 2, 1)) (f (1, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (1, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (1, 1, 1)) (f (0, 0, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 1, 1)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d7 : dist (f (0, 1, 1)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 1, 1)) (f (0, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (1, 2, 1)) (f (0, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d10 : dist (f (0, 0, 1)) (f (0, 2, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (1, 2, 1)) (f (0, 0, 1)) ^ 2 = dist (f (0, 0, 1)) (f (1, 2, 1)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (1, 2, 1)) (f (0, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 1)) (f (0, 1, 1)) (f (1, 2, 1)) (f (1, 1, 1))
  have h2 := isMid_of_half hX (m := f (0, 1, 1)) (x := f (0, 0, 1)) (y := f (0, 2, 1))
    (by linarith) (by linarith) (f (1, 2, 1))
  have he : e2 (0, 0, 1) (1, 2, 1) = 5 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 0)–(1, 1, 2)：二乗 6。 -/
theorem rep03 (hX : HasMid X) : Q X (0, 0, 0) (1, 1, 2) := by
  intro f hf
  have d2 : dist (f (0, 1, 1)) (f (1, 0, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (1, 0, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d4 : dist (f (0, 1, 1)) (f (1, 1, 2)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (1, 1, 2))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d5 : dist (f (1, 1, 2)) (f (1, 0, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 1, 2)) (q := (1, 0, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d6 : dist (f (1, 0, 1)) (f (0, 0, 0)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d7 : dist (f (0, 1, 0)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 0)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 1, 0)) (f (0, 2, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 0)) (q := (0, 2, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (1, 1, 2)) (f (0, 1, 0)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (1, 1, 2)) (q := (0, 1, 0))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d10 : dist (f (0, 0, 0)) (f (0, 2, 0)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 2, 0))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (1, 1, 2)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (1, 1, 2)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (1, 1, 2)) (f (0, 2, 0)) ^ 2 = dist (f (0, 2, 0)) (f (1, 1, 2)) ^ 2 := by rw [dist_comm]
  have d13 : dist (f (0, 1, 1)) (f (1, 2, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (1, 2, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d15 : dist (f (0, 1, 1)) (f (0, 2, 0)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 2, 0))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d16 : dist (f (0, 2, 0)) (f (1, 2, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 2, 0)) (q := (1, 2, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d17 : dist (f (1, 2, 1)) (f (1, 1, 2)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (1, 1, 2))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d18 : dist (f (1, 1, 2)) (f (0, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 1, 2)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 1, 1)) (f (1, 1, 2)) (f (1, 0, 1))
  have h2 := isMid_of_half hX (m := f (0, 1, 0)) (x := f (0, 0, 0)) (y := f (0, 2, 0))
    (by linarith) (by linarith) (f (1, 1, 2))
  have h3 := quad_of_mid hX (f (0, 1, 1)) (f (0, 2, 0)) (f (1, 2, 1)) (f (1, 1, 2))
  have he : e2 (0, 0, 0) (1, 1, 2) = 6 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 1)–(1, 1, 0)：二乗 3。 -/
theorem rep04 (hX : HasMid X) : Q X (0, 0, 1) (1, 1, 0) := by
  intro f hf
  have d1 : dist (f (0, 0, 1)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d2 : dist (f (0, 0, 1)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d3 : dist (f (1, 1, 0)) (f (0, 0, 1)) ^ 2 = dist (f (0, 0, 1)) (f (1, 1, 0)) ^ 2 := by rw [dist_comm]
  have d4 : dist (f (0, 0, 0)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d5 : dist (f (1, 1, 0)) (f (0, 0, 0)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 1, 0)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d6 : dist (f (1, 1, 0)) (f (0, 0, 2)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (1, 1, 0)) (q := (0, 0, 2))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have d7 : dist (f (0, 0, 1)) (f (1, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d8 : dist (f (0, 0, 2)) (f (1, 1, 0)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (0, 0, 2)) (q := (1, 1, 0))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have d10 : dist (f (1, 1, 1)) (f (1, 1, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 1, 1)) (q := (1, 1, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d11 : dist (f (1, 1, 1)) (f (0, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 1, 1)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d12 : dist (f (1, 1, 1)) (f (2, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 1, 1)) (q := (2, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d13 : dist (f (0, 1, 1)) (f (2, 1, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (2, 1, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d14 : dist (f (0, 0, 2)) (f (0, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 0, 2)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d15 : dist (f (0, 0, 2)) (f (2, 1, 1)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (0, 0, 2)) (q := (2, 1, 1))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have h1 := isMid_of_half hX (m := f (0, 0, 1)) (x := f (0, 0, 0)) (y := f (0, 0, 2))
    (by linarith) (by linarith) (f (1, 1, 0))
  have h2 := quad_of_mid hX (f (0, 0, 1)) (f (0, 0, 2)) (f (1, 1, 1)) (f (1, 1, 0))
  have h3 := isMid_of_half hX (m := f (1, 1, 1)) (x := f (0, 1, 1)) (y := f (2, 1, 1))
    (by linarith) (by linarith) (f (0, 0, 2))
  have he : e2 (0, 0, 1) (1, 1, 0) = 3 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 0)–(1, 1, 1)：二乗 3。 -/
theorem rep05 (hX : HasMid X) : Q X (0, 0, 0) (1, 1, 1) := by
  intro f hf
  have d2 : dist (f (0, 0, 1)) (f (1, 1, 0)) ^ 2 = 3 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 1, 0))
      (Q.of_canon (by decide) (rep04 hX)) hf 3 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (1, 1, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 1, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d5 : dist (f (1, 1, 1)) (f (1, 1, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 1, 1)) (q := (1, 1, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (1, 1, 0)) (f (0, 0, 0)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 1, 0)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 2 (by decide)
  have d7 : dist (f (0, 0, 0)) (f (1, 1, 2)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (1, 1, 2))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have d8 : dist (f (0, 0, 1)) (f (1, 1, 2)) ^ 2 = 3 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 1, 2))
      (Q.of_canon (by decide) (rep04 hX)) hf 3 (by decide)
  have d9 : dist (f (1, 1, 2)) (f (1, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 1, 2)) (q := (1, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d10 : dist (f (1, 1, 1)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (1, 1, 1)) ^ 2 := by rw [dist_comm]
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (1, 1, 1)) (f (1, 1, 0))
  have h2 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (1, 1, 2)) (f (1, 1, 1))
  have he : e2 (0, 0, 0) (1, 1, 1) = 3 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 1)–(1, 2, 0)：二乗 6。 -/
theorem rep06 (hX : HasMid X) : Q X (0, 0, 1) (1, 2, 0) := by
  intro f hf
  have d1 : dist (f (0, 0, 0)) (f (1, 2, 1)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (1, 2, 1))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (1, 2, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 2, 1))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d5 : dist (f (1, 2, 1)) (f (1, 2, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (1, 2, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (1, 2, 0)) (f (0, 0, 0)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (1, 2, 0)) (q := (0, 0, 0))
      (Q.of_canon (by decide) (rep01 hX)) hf 5 (by decide)
  have d7 : dist (f (0, 1, 1)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 1, 1)) (f (0, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (1, 2, 0)) (f (0, 1, 1)) ^ 2 = 3 := by
    exact_mod_cast Q.val (p := (1, 2, 0)) (q := (0, 1, 1))
      (Q.of_canon (by decide) (rep04 hX)) hf 3 (by decide)
  have d10 : dist (f (0, 0, 1)) (f (0, 2, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (1, 2, 0)) (f (0, 0, 1)) ^ 2 = dist (f (0, 0, 1)) (f (1, 2, 0)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (1, 2, 0)) (f (0, 2, 1)) ^ 2 = 2 := by
    exact_mod_cast Q.val (p := (1, 2, 0)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 2 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (1, 2, 1)) (f (1, 2, 0))
  have h2 := isMid_of_half hX (m := f (0, 1, 1)) (x := f (0, 0, 1)) (y := f (0, 2, 1))
    (by linarith) (by linarith) (f (1, 2, 0))
  have he : e2 (0, 0, 1) (1, 2, 0) = 6 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 0)–(0, 2, 2)：二乗 8。 -/
theorem rep07 (hX : HasMid X) : Q X (0, 0, 0) (0, 2, 2) := by
  intro f hf
  have d2 : dist (f (0, 0, 1)) (f (0, 2, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (0, 2, 2)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 2, 2))
      (Q.of_canon (by decide) (rep01 hX)) hf 5 (by decide)
  have d5 : dist (f (0, 2, 2)) (f (0, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 2, 2)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (0, 2, 1)) (f (0, 0, 0)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 2, 1)) (q := (0, 0, 0))
      (Q.of_canon (by decide) (rep01 hX)) hf 5 (by decide)
  have d7 : dist (f (0, 0, 1)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 0, 1)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (0, 2, 2)) (f (0, 0, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 2, 2)) (q := (0, 0, 1))
      (Q.of_canon (by decide) (rep01 hX)) hf 5 (by decide)
  have d10 : dist (f (0, 0, 0)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (0, 2, 2)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (0, 2, 2)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (0, 2, 2)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 2, 2)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (0, 2, 2)) (f (0, 2, 1))
  have h2 := isMid_of_half hX (m := f (0, 0, 1)) (x := f (0, 0, 0)) (y := f (0, 0, 2))
    (by linarith) (by linarith) (f (0, 2, 2))
  have he : e2 (0, 0, 0) (0, 2, 2) = 8 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 1)–(2, 2, 1)：二乗 8。 -/
theorem rep08 (hX : HasMid X) : Q X (0, 0, 1) (2, 2, 1) := by
  intro f hf
  have d2 : dist (f (0, 1, 1)) (f (2, 1, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (2, 1, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d3 : dist (f (0, 0, 1)) (f (0, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 1, 1)) (f (2, 2, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (2, 2, 1))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d5 : dist (f (2, 2, 1)) (f (2, 1, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (2, 2, 1)) (q := (2, 1, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (2, 1, 1)) (f (0, 0, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (2, 1, 1)) (q := (0, 0, 1))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d7 : dist (f (0, 1, 1)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 1, 1)) (f (0, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 1, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (2, 2, 1)) (f (0, 1, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (2, 2, 1)) (q := (0, 1, 1))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d10 : dist (f (0, 0, 1)) (f (0, 2, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (2, 2, 1)) (f (0, 0, 1)) ^ 2 = dist (f (0, 0, 1)) (f (2, 2, 1)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (2, 2, 1)) (f (0, 2, 1)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (2, 2, 1)) (q := (0, 2, 1))
      (Q.of_local (by decide)) hf 4 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 1)) (f (0, 1, 1)) (f (2, 2, 1)) (f (2, 1, 1))
  have h2 := isMid_of_half hX (m := f (0, 1, 1)) (x := f (0, 0, 1)) (y := f (0, 2, 1))
    (by linarith) (by linarith) (f (2, 2, 1))
  have he : e2 (0, 0, 1) (2, 2, 1) = 8 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 0)–(1, 2, 2)：二乗 9。 -/
theorem rep09 (hX : HasMid X) : Q X (0, 0, 0) (1, 2, 2) := by
  intro f hf
  have d2 : dist (f (0, 0, 1)) (f (1, 2, 1)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 2, 1))
      (Q.of_canon (by decide) (rep02 hX)) hf 5 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (1, 2, 2)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (1, 2, 2))
      (Q.of_canon (by decide) (rep06 hX)) hf 6 (by decide)
  have d5 : dist (f (1, 2, 2)) (f (1, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (1, 2, 2)) (q := (1, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (1, 2, 1)) (f (0, 0, 0)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (1, 2, 1)) (q := (0, 0, 0))
      (Q.of_canon (by decide) (rep03 hX)) hf 6 (by decide)
  have d7 : dist (f (0, 0, 1)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 0, 1)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (1, 2, 2)) (f (0, 0, 1)) ^ 2 = 6 := by
    exact_mod_cast Q.val (p := (1, 2, 2)) (q := (0, 0, 1))
      (Q.of_canon (by decide) (rep06 hX)) hf 6 (by decide)
  have d10 : dist (f (0, 0, 0)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (1, 2, 2)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (1, 2, 2)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (1, 2, 2)) (f (0, 0, 2)) ^ 2 = 5 := by
    exact_mod_cast Q.val (p := (1, 2, 2)) (q := (0, 0, 2))
      (Q.of_canon (by decide) (rep01 hX)) hf 5 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (1, 2, 2)) (f (1, 2, 1))
  have h2 := isMid_of_half hX (m := f (0, 0, 1)) (x := f (0, 0, 0)) (y := f (0, 0, 2))
    (by linarith) (by linarith) (f (1, 2, 2))
  have he : e2 (0, 0, 0) (1, 2, 2) = 9 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 型 (0, 0, 0)–(2, 2, 2)：二乗 12。 -/
theorem rep10 (hX : HasMid X) : Q X (0, 0, 0) (2, 2, 2) := by
  intro f hf
  have d2 : dist (f (0, 0, 1)) (f (2, 2, 1)) ^ 2 = 8 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (2, 2, 1))
      (Q.of_canon (by decide) (rep08 hX)) hf 8 (by decide)
  have d3 : dist (f (0, 0, 0)) (f (0, 0, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d4 : dist (f (0, 0, 1)) (f (2, 2, 2)) ^ 2 = 9 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (2, 2, 2))
      (Q.of_canon (by decide) (rep09 hX)) hf 9 (by decide)
  have d5 : dist (f (2, 2, 2)) (f (2, 2, 1)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (2, 2, 2)) (q := (2, 2, 1))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d6 : dist (f (2, 2, 1)) (f (0, 0, 0)) ^ 2 = 9 := by
    exact_mod_cast Q.val (p := (2, 2, 1)) (q := (0, 0, 0))
      (Q.of_canon (by decide) (rep09 hX)) hf 9 (by decide)
  have d7 : dist (f (0, 0, 1)) (f (0, 0, 0)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 0))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d8 : dist (f (0, 0, 1)) (f (0, 0, 2)) ^ 2 = 1 := by
    exact_mod_cast Q.val (p := (0, 0, 1)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 1 (by decide)
  have d9 : dist (f (2, 2, 2)) (f (0, 0, 1)) ^ 2 = 9 := by
    exact_mod_cast Q.val (p := (2, 2, 2)) (q := (0, 0, 1))
      (Q.of_canon (by decide) (rep09 hX)) hf 9 (by decide)
  have d10 : dist (f (0, 0, 0)) (f (0, 0, 2)) ^ 2 = 4 := by
    exact_mod_cast Q.val (p := (0, 0, 0)) (q := (0, 0, 2))
      (Q.of_local (by decide)) hf 4 (by decide)
  have d11 : dist (f (2, 2, 2)) (f (0, 0, 0)) ^ 2 = dist (f (0, 0, 0)) (f (2, 2, 2)) ^ 2 := by rw [dist_comm]
  have d12 : dist (f (2, 2, 2)) (f (0, 0, 2)) ^ 2 = 8 := by
    exact_mod_cast Q.val (p := (2, 2, 2)) (q := (0, 0, 2))
      (Q.of_canon (by decide) (rep07 hX)) hf 8 (by decide)
  have h1 := quad_of_mid hX (f (0, 0, 0)) (f (0, 0, 1)) (f (2, 2, 2)) (f (2, 2, 1))
  have h2 := isMid_of_half hX (m := f (0, 0, 1)) (x := f (0, 0, 0)) (y := f (0, 0, 2))
    (by linarith) (by linarith) (f (2, 2, 2))
  have he : e2 (0, 0, 0) (2, 2, 2) = 12 := by norm_num [e2, e2Z]
  rw [he]
  linarith

/-- 上で距離を決めた 10 個の代表。 -/
def reps : List (P × P) :=
  [((0, 0, 0), (0, 1, 2)),
   ((0, 0, 1), (1, 2, 1)),
   ((0, 0, 0), (1, 1, 2)),
   ((0, 0, 1), (1, 1, 0)),
   ((0, 0, 0), (1, 1, 1)),
   ((0, 0, 1), (1, 2, 0)),
   ((0, 0, 0), (0, 2, 2)),
   ((0, 0, 1), (2, 2, 1)),
   ((0, 0, 0), (1, 2, 2)),
   ((0, 0, 0), (2, 2, 2))]

/-- 標準形は、`Local` か、上で決めた 10 個の代表のどれか。 -/
theorem canon_cases : ∀ t : P × P, Local (canon t).1 (canon t).2 ∨ canon t ∈ reps := by
  decide +kernel

theorem Q_reps (hX : HasMid X) : ∀ t ∈ reps, Q X t.1 t.2 := by
  simp only [reps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨rep01 hX, rep02 hX, rep03 hX, rep04 hX, rep05 hX, rep06 hX, rep07 hX, rep08 hX, rep09 hX, rep10 hX⟩

/-- どの 2 点の組でも `Q` が成り立つ。 -/
theorem Q_all (hX : HasMid X) (p q : P) : Q X p q :=
  Q.of_canon' (t := (p, q)) <| (canon_cases (p, q)).elim Q.of_local (Q_reps hX _)

/-- 塊の 27 点のすべての距離が Euclid の値になる。 -/
theorem block_rigid (hX : HasMid X) (f : P → X)
    (hloc : ∀ p q : P, Local p q → dist (f p) (f q) ^ 2 = e2 p q) :
    ∀ p q : P, dist (f p) (f q) ^ 2 = e2 p q :=
  fun p q => Q_all hX p q f hloc

/-- 1×2 の長方形の対角線。 -/
theorem knight (hX : HasMid X) (f : P → X)
    (hloc : ∀ p q : P, Local p q → dist (f p) (f q) ^ 2 = e2 p q) :
    dist (f (2, 2, 1)) (f (0, 1, 1)) ^ 2 = 5 := by
  exact_mod_cast (Q_all hX _ _).val hloc 5 (by decide)

/-- 2×2 の正方形の対角線。 -/
theorem long_diag (hX : HasMid X) (f : P → X)
    (hloc : ∀ p q : P, Local p q → dist (f p) (f q) ^ 2 = e2 p q) :
    dist (f (2, 0, 1)) (f (0, 2, 1)) ^ 2 = 8 := by
  exact_mod_cast (Q_all hX _ _).val hloc 8 (by decide)

/-- 単位立方体の空間対角線。 -/
theorem space_diag (hX : HasMid X) (f : P → X)
    (hloc : ∀ p q : P, Local p q → dist (f p) (f q) ^ 2 = e2 p q) :
    dist (f (1, 1, 1)) (f (2, 2, 2)) ^ 2 = 3 := by
  exact_mod_cast (Q_all hX _ _).val hloc 3 (by decide)

end

/-! ## `block_rigid` の仮定が同時に成り立つことの証人 -/

/-- 内積空間では実際の中点が中点不等式を満たす
（証明は `DIMENTION/CubeRigid.lean` の `inner_isMid` の写し）。 -/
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

/-- 格子点を 3 次元 Euclid 空間の同じ座標の点に送る写像。 -/
noncomputable def emb (p : P) : EuclideanSpace ℝ (Fin 3) :=
  !₂[((p.1 : ℕ) : ℝ), ((p.2.1 : ℕ) : ℝ), ((p.2.2 : ℕ) : ℝ)]

/-- `emb` の像の距離の二乗は座標の差の二乗和。 -/
theorem emb_dist (p q : P) : dist (emb p) (emb q) ^ 2 = e2 p q := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [emb, e2, e2Z, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- `block_rigid` の仮定は、3 次元 Euclid 空間と `emb` で同時に成り立つ。 -/
theorem emb_witness : HasMid (EuclideanSpace ℝ (Fin 3)) ∧
    ∀ p q : P, Local p q → dist (emb p) (emb q) ^ 2 = e2 p q :=
  ⟨inner_hasMid _, fun p q _ => emb_dist p q⟩

/-! ## 格子全体 ℤ³ での剛性 -/

/-- 3 次元の整数格子。 -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- 座標の差の二乗和（実数値）。 -/
def e2z (p q : Z3) : ℝ :=
  (((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 : ℤ) : ℝ)

/-- 同じ単位正方形の頂点どうし、または同じ格子直線の上で 2 以内の点どうし：
ある座標が等しく、かつ（全座標の差の絶対値が 1 以下、または 2 つの座標が等しく
残りの座標の差の絶対値が 2 以下）。 -/
def LocalZ (p q : Z3) : Prop :=
  (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) ∧
  ((|p.1 - q.1| ≤ 1 ∧ |p.2.1 - q.2.1| ≤ 1 ∧ |p.2.2 - q.2.2| ≤ 1) ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ |p.2.2 - q.2.2| ≤ 2) ∨
    (p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ |p.2.1 - q.2.1| ≤ 2) ∨
    (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 ∧ |p.1 - q.1| ≤ 2))

section
variable {X : Type*} [MetricSpace X]

/-- 全座標の差の絶対値が 1 以下の組：`p` を中心とする塊に `block_rigid` を当てる。 -/
theorem lattice_near (hX : HasMid X) (f : Z3 → X)
    (hloc : ∀ p q : Z3, LocalZ p q → dist (f p) (f q) ^ 2 = e2z p q) (p q : Z3)
    (h1 : |p.1 - q.1| ≤ 1) (h2 : |p.2.1 - q.2.1| ≤ 1) (h3 : |p.2.2 - q.2.2| ≤ 1) :
    dist (f p) (f q) ^ 2 = e2z p q := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp only [abs_le] at h1 h2 h3
  have ex : ∀ a b : ℤ, -1 ≤ a - b ∧ a - b ≤ 1 → ∃ i : Fin 3, b = a - 1 + ((i : ℕ) : ℤ) :=
    fun a b h => ⟨⟨(b - a + 1).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, rfl⟩ := ex _ _ h1
  obtain ⟨j, rfl⟩ := ex _ _ h2
  obtain ⟨k, rfl⟩ := ex _ _ h3
  have key := block_rigid hX
    (fun t : P => f (p1 - 1 + ((t.1 : ℕ) : ℤ), p2 - 1 + ((t.2.1 : ℕ) : ℤ),
      p3 - 1 + ((t.2.2 : ℕ) : ℤ))) (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only
      rw [hloc]
      · simp only [e2z, e2, e2Z]
        push_cast
        ring
      · simp only [Local, abs_le, Fin.ext_iff] at h
        simp only [LocalZ, abs_le]
        have := a.2; have := b.2; have := c.2
        have := a'.2; have := b'.2; have := c'.2
        omega) (1, 1, 1) (i, j, k)
  simp only [Fin.val_one, Nat.cast_one, sub_add_cancel] at key
  rw [key]
  simp only [e2z, e2, e2Z, Fin.val_one]
  push_cast
  ring

/-- 1 段の決定：`M` は `A, Y` の中点、`R` は `Q` の 1 つ手前。
下界は中点不等式、上界は四点不等式から出る。 -/
theorem lattice_step (hX : HasMid X) {A M Y R Q : X} {a b c e s : ℝ}
    (h1 : dist A M ^ 2 = 1) (h2 : dist M Y ^ 2 = 1) (h3 : dist A Y ^ 2 = 4)
    (h4 : dist R Q ^ 2 = 1) (h5 : dist M Q ^ 2 = a) (h6 : dist Y Q ^ 2 = b)
    (h7 : dist A R ^ 2 = c) (h8 : dist M R ^ 2 = e)
    (lo : s = 2 * a + 2 - b) (hi : s = 2 + a + c - e) : dist A Q ^ 2 = s := by
  have l := isMid_of_half hX (m := M) (x := A) (y := Y)
    (by rw [dist_comm, h1, h3]; norm_num) (by rw [h2, h3]; norm_num) Q
  have u := quad_of_mid hX A M Q R
  rw [dist_comm Q M, dist_comm Q A, dist_comm Q Y] at l
  rw [dist_comm Q R, dist_comm R A] at u
  linarith

/-- 格子全体の剛性：単位正方形と長さ 2 の格子の線分だけが Euclid の距離を持てば、
ℤ³ のすべての距離が Euclid の値になる。 -/
theorem lattice_rigid {X : Type*} [MetricSpace X] (hX : HasMid X) (f : Z3 → X)
    (hloc : ∀ p q : Z3, LocalZ p q → dist (f p) (f q) ^ 2 = e2z p q) :
    ∀ p q : Z3, dist (f p) (f q) ^ 2 = e2z p q := by
  suffices H : ∀ n : ℕ, ∀ p q : Z3,
      (p.1 - q.1).natAbs + (p.2.1 - q.2.1).natAbs + (p.2.2 - q.2.2).natAbs = n →
        dist (f p) (f q) ^ 2 = e2z p q from fun p q => H _ p q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ hn
    simp only at hn
    by_cases hnear : |p1 - q1| ≤ 1 ∧ |p2 - q2| ≤ 1 ∧ |p3 - q3| ≤ 1
    · exact lattice_near hX f hloc _ _ hnear.1 hnear.2.1 hnear.2.2
    -- 差が 2 以上の座標の向きの単位ベクトル `(u1, u2, u3)` を取る
    obtain ⟨u1, u2, u3, hu⟩ : ∃ u1 u2 u3 : ℤ,
        (u1 = 1 ∧ u2 = 0 ∧ u3 = 0 ∧ 2 ≤ q1 - p1) ∨ (u1 = -1 ∧ u2 = 0 ∧ u3 = 0 ∧ 2 ≤ p1 - q1) ∨
        (u1 = 0 ∧ u2 = 1 ∧ u3 = 0 ∧ 2 ≤ q2 - p2) ∨ (u1 = 0 ∧ u2 = -1 ∧ u3 = 0 ∧ 2 ≤ p2 - q2) ∨
        (u1 = 0 ∧ u2 = 0 ∧ u3 = 1 ∧ 2 ≤ q3 - p3) ∨
        (u1 = 0 ∧ u2 = 0 ∧ u3 = -1 ∧ 2 ≤ p3 - q3) := by
      simp only [abs_le] at hnear
      by_cases c1 : 2 ≤ q1 - p1
      · exact ⟨1, 0, 0, by omega⟩
      by_cases c2 : 2 ≤ p1 - q1
      · exact ⟨-1, 0, 0, by omega⟩
      by_cases c3 : 2 ≤ q2 - p2
      · exact ⟨0, 1, 0, by omega⟩
      by_cases c4 : 2 ≤ p2 - q2
      · exact ⟨0, -1, 0, by omega⟩
      by_cases c5 : 2 ≤ q3 - p3
      · exact ⟨0, 0, 1, by omega⟩
      · exact ⟨0, 0, -1, by omega⟩
    have L : ∀ (p q : Z3) (v : ℝ), LocalZ p q → e2z p q = v → dist (f p) (f q) ^ 2 = v :=
      fun p q v h hv => (hloc p q h).trans hv
    refine lattice_step hX (M := f (p1 + u1, p2 + u2, p3 + u3))
      (Y := f (p1 + 2 * u1, p2 + 2 * u2, p3 + 2 * u3)) (R := f (q1 - u1, q2 - u2, q3 - u3))
      (L _ _ _ ?_ ?_) (L _ _ _ ?_ ?_) (L _ _ _ ?_ ?_) (L _ _ _ ?_ ?_)
      (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl) ?_ ?_ <;>
    rcases hu with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩ <;>
    first
    | (simp only [LocalZ, abs_le]; omega)
    | (simp only [e2z]; push_cast; ring)

end

/-! ## `lattice_rigid` の仮定が同時に成り立つことの証人 -/

/-- 整数格子の点を 3 次元 Euclid 空間の同じ座標の点に送る写像。 -/
noncomputable def embZ (p : Z3) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- `embZ` の像の距離の二乗は座標の差の二乗和。 -/
theorem embZ_dist (p q : Z3) : dist (embZ p) (embZ q) ^ 2 = e2z p q := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [embZ, e2z, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- `lattice_rigid` の仮定は、3 次元 Euclid 空間と `embZ` で同時に成り立つ。 -/
theorem embZ_witness : HasMid (EuclideanSpace ℝ (Fin 3)) ∧
    ∀ p q : Z3, LocalZ p q → dist (embZ p) (embZ q) ^ 2 = e2z p q :=
  ⟨inner_hasMid _, fun p q _ => embZ_dist p q⟩

end DIMENTION.LatticeRigid
