import Mathlib

/-!
# TowerMetric — 有限の擬距離の「系」から、塔の合併として可算の擬距離空間を作る

計画書 PLAN_MIDPOINT.md の §3.6（塔と合併）と段 C1–C3 を、テンソルを抽象化した形で形式化する。
テンソルは出てこない。

* `Sys`：有限の者の型 `J : Type` の上の「値段」`Obj J`、その擬距離 `dist`、1 者を足す延長 `Ext`、
  2 者を比 `t` で分ける者を足す延長の存在 `between`。
  テンソルの側（TensorGeodesic.lean）では `Obj J = SpectralPoint K J`、`dist = SpectralPoint.d`、
  `Ext = Extends`、`ext_dist = Extends.d_some`、`exists_ext = exists_extends`、
  `between = exact_extension`、`dist_self = d_self`、`dist_comm = d_comm`、
  `dist_triangle = d_triangle`（者が相異なる場合）、`dist_nonneg = d_nonneg` がそのまま入る形にした
  （このファイルは Mathlib だけを import するので、その実体化はここでは書いていない）。
* 塔：者の型 `Iter J₀ n = Option^n J₀`、段 `n` の値段 `tower S P₀ n`。段 `n` で課題
  `task n = enum (Nat.unpair n).2`（`(x, y, t)`、`x y : J₀ ⊕ ℕ`、`t : ℚ`）をこなす。
* 合併：点の型 `Tower S P₀ = J₀ ⊕ ℕ`（`inl j` は段 0 の者、`inr n` は段 `n+1` で足した者 `none`）。
  各点の各段での代表 `rep x N : Option (Iter J₀ N)`（生まれる前は `none`）。距離は十分上の段の距離で、
  段に依らない（`distAt_stable`）。依存型の等式の書き換え（cast）は使っていない。

原典に無い限定（備考）：
* 者の型を `Type`（宇宙 0）の有限型に、新しい者の型を `Option J`（新しい者は `none`）に固定した。
* 足す点は可算個（有理数の比の課題だけ）。実数の比・完備化はこのファイルでは扱わない。
* 出発点は有限の者の型の上の 1 つの値段。
* 延長の選び方は選択公理（`Classical.choose`）。

述語 `IsBetween`・`Busemann`・`Crossing`・`UniformBetween` は CurvatureMetric.lean の定義の**写し**
（同じ本体。import しないために写した）。
-/

namespace DIMENTION.TowerMetric

open Filter Topology
open scoped RealInnerProductSpace

/-! ## 0. 距離の述語（CurvatureMetric.lean の写し） -/

section Defs

variable {X : Type*}

/-- 写し（CurvatureMetric.IsBetween）：`p` は `a` から `b` への比 `t` の区間点。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- 写し（CurvatureMetric.Busemann）：(B) 式。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- 写し（CurvatureMetric.Crossing）：(C) 交差の 8 点不等式。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

/-- 写し（CurvatureMetric.UniformBetween）：区間点のほぼ一意性（一様版）。原典に無い条件。 -/
def UniformBetween (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

end Defs

/-! ## 1. 系 -/

/-- 系：有限の者の型 `J` の上の値段 `Obj J` と、その擬距離・延長・区間点の延長の存在。
三角不等式は者が相異なる場合だけを要求する（テンソルの側の `d_triangle` の形）。一般の場合は
`dist_self`・`dist_nonneg` から出る（`Sys.triangle`）。`x = y` の場合の区間点は要求しない
（塔の側で `x` 自身を区間点にする）。 -/
structure Sys : Type 1 where
  /-- 者の型 `J` の上の値段。 -/
  Obj : (J : Type) → [Fintype J] → [DecidableEq J] → Type
  /-- 値段の擬距離。 -/
  dist : ∀ {J : Type} [Fintype J] [DecidableEq J], Obj J → J → J → ℝ
  dist_self : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a : J), dist P a a = 0
  dist_comm : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a b : J),
    dist P a b = dist P b a
  dist_nonneg : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a b : J), 0 ≤ dist P a b
  dist_triangle : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) {a b c : J},
    a ≠ b → b ≠ c → a ≠ c → dist P a c ≤ dist P a b + dist P b c
  /-- 延長：`P'` は `P` に者 `none` を 1 人足したもの。 -/
  Ext : ∀ {J : Type} [Fintype J] [DecidableEq J], Obj (Option J) → Obj J → Prop
  ext_dist : ∀ {J : Type} [Fintype J] [DecidableEq J] {P' : Obj (Option J)} {P : Obj J},
    Ext P' P → ∀ a b : J, dist P' (some a) (some b) = dist P a b
  exists_ext : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J), ∃ P' : Obj (Option J), Ext P' P
  between : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) {x y : J}, x ≠ y →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∃ P' : Obj (Option J), Ext P' P ∧
      dist P' (some x) none = t * dist P x y ∧ dist P' none (some y) = (1 - t) * dist P x y

namespace Sys

variable (S : Sys)

/-- 一般の三角不等式（者の重なりを許す）。 -/
theorem triangle {J : Type} [Fintype J] [DecidableEq J] (P : S.Obj J) (a b c : J) :
    S.dist P a c ≤ S.dist P a b + S.dist P b c := by
  by_cases hab : a = b
  · subst hab; rw [S.dist_self]; linarith
  by_cases hbc : b = c
  · subst hbc; rw [S.dist_self]; linarith
  by_cases hac : a = c
  · subst hac; rw [S.dist_self]
    exact add_nonneg (S.dist_nonneg P _ _) (S.dist_nonneg P _ _)
  exact S.dist_triangle P hab hbc hac

/-- 系の全ての値段の距離が `Busemann`。 -/
def AllBusemann : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J), Busemann (S.dist P)

/-- 系の全ての値段の距離が `Crossing`。 -/
def AllCrossing : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J), Crossing (S.dist P)

/-- `UniformBetween` の一様版：`η` は `ε` だけで決まり、者の型 `J` にも値段 `P` にも依らない。 -/
def AllUniformBetween : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J)
    (R t : ℝ) (a b p q : J), S.dist P a b ≤ R → IsBetween (S.dist P) t p a b →
    S.dist P a q ≤ t * S.dist P a b + η * R → S.dist P q b ≤ (1 - t) * S.dist P a b + η * R →
    S.dist P p q ≤ ε * R

end Sys

/-! ## 2. 塔の者の型 -/

section Iter

variable (J₀ : Type) [Fintype J₀] [DecidableEq J₀]

/-- 段 `n` の者の型 `Option^n J₀`。 -/
def Iter : ℕ → Type
  | 0 => J₀
  | n + 1 => Option (Iter n)

instance iterFintype : (n : ℕ) → Fintype (Iter J₀ n)
  | 0 => inferInstanceAs (Fintype J₀)
  | n + 1 => letI := iterFintype n; inferInstanceAs (Fintype (Option (Iter J₀ n)))

instance iterDecEq : (n : ℕ) → DecidableEq (Iter J₀ n)
  | 0 => inferInstanceAs (DecidableEq J₀)
  | n + 1 => letI := iterDecEq n; inferInstanceAs (DecidableEq (Option (Iter J₀ n)))

variable {J₀}

/-- 古い者を 1 つ上の段へ（`some`）。 -/
def up {n : ℕ} (a : Iter J₀ n) : Iter J₀ (n + 1) := some a

/-- 段 `n+1` で足した者（`none`）。 -/
def newPt (n : ℕ) : Iter J₀ (n + 1) := none

omit [Fintype J₀] [DecidableEq J₀] in
theorem up_injective {n : ℕ} : Function.Injective (up : Iter J₀ n → Iter J₀ (n + 1)) :=
  Option.some_injective _

/-- 点の生まれる段：`inl j` は 0、`inr n` は `n+1`。 -/
def birth : J₀ ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr n => n + 1

/-- 点 `x` の段 `N` での代表（生まれる前は `none`）。 -/
def rep (x : J₀ ⊕ ℕ) : (N : ℕ) → Option (Iter J₀ N)
  | 0 => Sum.elim (fun j => some j) (fun _ => none) x
  | N + 1 => (rep x N).elim (if x = .inr N then some (newPt N) else none) (fun a => some (up a))

omit [Fintype J₀] in
theorem rep_succ_of_some {x : J₀ ⊕ ℕ} {N : ℕ} {a : Iter J₀ N} (h : rep x N = some a) :
    rep x (N + 1) = some (up a) := by
  show (rep x N).elim _ _ = _
  rw [h]; rfl

omit [Fintype J₀] in
theorem rep_none_of_lt {x : J₀ ⊕ ℕ} : ∀ {N : ℕ}, N < birth x → rep x N = none
  | 0, h => by
    cases x with
    | inl j => simp [birth] at h
    | inr n => rfl
  | N + 1, h => by
    have h' : rep x N = none := rep_none_of_lt (by omega)
    show (rep x N).elim _ _ = _
    rw [h']
    have hx : x ≠ .inr N := by
      rintro rfl; simp [birth] at h
    simp [Option.elim, hx]

omit [Fintype J₀] in
theorem rep_new (n : ℕ) : rep (J₀ := J₀) (.inr n) (n + 1) = some (newPt n) := by
  show (rep (.inr n) n).elim _ _ = _
  rw [rep_none_of_lt (by simp [birth])]
  simp [Option.elim]

omit [Fintype J₀] in
theorem rep_isSome {x : J₀ ⊕ ℕ} : ∀ {N : ℕ}, birth x ≤ N → ∃ a, rep x N = some a
  | 0, h => by
    cases x with
    | inl j => exact ⟨j, rfl⟩
    | inr n => simp [birth] at h
  | N + 1, h => by
    rcases Nat.lt_or_ge N (birth x) with hl | hl
    · have hb : birth x = N + 1 := by omega
      cases x with
      | inl j => simp [birth] at hb
      | inr n =>
        simp only [birth, Nat.add_right_cancel_iff] at hb
        subst hb
        exact ⟨_, rep_new n⟩
    · obtain ⟨a, ha⟩ := rep_isSome hl
      exact ⟨_, rep_succ_of_some ha⟩

/-- 課題の型：`(x, y, t)`。 -/
abbrev TaskT (J₀ : Type) := (J₀ ⊕ ℕ) × (J₀ ⊕ ℕ) × ℚ

omit [DecidableEq J₀] in
theorem exists_enum : ∃ f : ℕ → TaskT J₀, Function.Surjective f :=
  haveI : Nonempty (TaskT J₀) := ⟨(.inr 0, .inr 0, 0)⟩
  exists_surjective_nat _

/-- 課題の枚挙（全射、選択公理で選ぶ）。 -/
noncomputable def enum : ℕ → TaskT J₀ := Classical.choose (exists_enum (J₀ := J₀))

omit [DecidableEq J₀] in
theorem enum_surjective : Function.Surjective (enum (J₀ := J₀)) :=
  Classical.choose_spec (exists_enum (J₀ := J₀))

/-- 段 `n` でこなす課題：番号 `(Nat.unpair n).2` の課題。 -/
noncomputable def task (n : ℕ) : TaskT J₀ := enum (Nat.unpair n).2

end Iter

/-! ## 3. 塔 -/

section Tower

variable (S : Sys) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]

/-- 段 `n` から段 `n+1` への良い延長：延長であり、課題 `task n = (x, y, t)` の `x, y` が段 `n` に
相異なる代表 `a, b` を持ち `0 ≤ t ≤ 1` なら、新しい者は `a, b` を比 `t` で分ける。 -/
def Good (n : ℕ) (Q : S.Obj (Iter J₀ n)) (Q' : S.Obj (Iter J₀ (n + 1))) : Prop :=
  S.Ext (J := Iter J₀ n) Q' Q ∧ ∀ a b : Iter J₀ n, rep (task n).1 n = some a →
    rep (task n).2.1 n = some b → a ≠ b → (0 : ℝ) ≤ (task (J₀ := J₀) n).2.2 →
    ((task (J₀ := J₀) n).2.2 : ℝ) ≤ 1 →
    S.dist Q' (up a) (newPt n) = (task (J₀ := J₀) n).2.2 * S.dist Q a b ∧
    S.dist Q' (newPt n) (up b) = (1 - (task (J₀ := J₀) n).2.2) * S.dist Q a b

theorem exists_good (n : ℕ) (Q : S.Obj (Iter J₀ n)) : ∃ Q', Good S n Q Q' := by
  by_cases h : ∃ a b : Iter J₀ n, rep (task n).1 n = some a ∧ rep (task n).2.1 n = some b ∧ a ≠ b ∧
      (0 : ℝ) ≤ (task (J₀ := J₀) n).2.2 ∧ ((task (J₀ := J₀) n).2.2 : ℝ) ≤ 1
  · obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := h
    obtain ⟨P', hP', e1, e2⟩ := S.between (J := Iter J₀ n) Q hab h0 h1
    refine ⟨P', hP', fun a' b' ha' hb' _ _ _ => ?_⟩
    have : a' = a := Option.some_injective _ (ha'.symm.trans ha)
    subst this
    have : b' = b := Option.some_injective _ (hb'.symm.trans hb)
    subst this
    exact ⟨e1, e2⟩
  · obtain ⟨P', hP'⟩ := S.exists_ext (J := Iter J₀ n) Q
    exact ⟨P', hP', fun a b ha hb hab h0 h1 => absurd ⟨a, b, ha, hb, hab, h0, h1⟩ h⟩

/-- 塔：段 0 は与えられた `P₀`、段 `n+1` は段 `n` の良い延長（選択公理で選ぶ）。 -/
noncomputable def tower (P₀ : S.Obj J₀) : (n : ℕ) → S.Obj (Iter J₀ n)
  | 0 => P₀
  | n + 1 => Classical.choose (exists_good S n (tower P₀ n))

variable (P₀ : S.Obj J₀)

theorem tower_good (n : ℕ) : Good S n (tower S P₀ n) (tower S P₀ (n + 1)) :=
  Classical.choose_spec (exists_good S n (tower S P₀ n))

theorem tower_ext (n : ℕ) : S.Ext (J := Iter J₀ n) (tower S P₀ (n + 1)) (tower S P₀ n) :=
  (tower_good S P₀ n).1

theorem tower_dist_up (n : ℕ) (a b : Iter J₀ n) :
    S.dist (tower S P₀ (n + 1)) (up a) (up b) = S.dist (tower S P₀ n) a b :=
  S.ext_dist (tower_ext S P₀ n) a b

/-- 段 `N` での距離（どちらかが生まれていなければ 0）。 -/
noncomputable def distAt (N : ℕ) (x y : J₀ ⊕ ℕ) : ℝ :=
  match rep x N, rep y N with
  | some a, some b => S.dist (tower S P₀ N) a b
  | _, _ => 0

theorem distAt_of {N : ℕ} {x y : J₀ ⊕ ℕ} {a b : Iter J₀ N} (ha : rep x N = some a)
    (hb : rep y N = some b) : distAt S P₀ N x y = S.dist (tower S P₀ N) a b := by
  unfold distAt; rw [ha, hb]

theorem distAt_succ {N : ℕ} {x y : J₀ ⊕ ℕ} (hx : birth x ≤ N) (hy : birth y ≤ N) :
    distAt S P₀ (N + 1) x y = distAt S P₀ N x y := by
  obtain ⟨a, ha⟩ := rep_isSome hx
  obtain ⟨b, hb⟩ := rep_isSome hy
  rw [distAt_of S P₀ (rep_succ_of_some ha) (rep_succ_of_some hb), distAt_of S P₀ ha hb,
    tower_dist_up]

/-- 段に依らない：両点が生まれた段 `M` より上の段 `N` での距離は段 `M` での距離。 -/
theorem distAt_stable {M N : ℕ} {x y : J₀ ⊕ ℕ} (hx : birth x ≤ M) (hy : birth y ≤ M) (h : M ≤ N) :
    distAt S P₀ N x y = distAt S P₀ M x y := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hMN ih => rw [distAt_succ S P₀ (hx.trans hMN) (hy.trans hMN), ih]

/-- 合併の点の型（`J₀ ⊕ ℕ` の別名。距離の入れ物）。 -/
def Tower (S : Sys) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (_P₀ : S.Obj J₀) : Type := J₀ ⊕ ℕ

instance : DecidableEq (Tower S P₀) := inferInstanceAs (DecidableEq (J₀ ⊕ ℕ))

instance : Countable (Tower S P₀) := inferInstanceAs (Countable (J₀ ⊕ ℕ))

/-- 合併の擬距離：両点が生まれた最初の段での距離。 -/
noncomputable def tdist (x y : J₀ ⊕ ℕ) : ℝ := distAt S P₀ (max (birth x) (birth y)) x y

theorem tdist_eq {N : ℕ} {x y : J₀ ⊕ ℕ} {a b : Iter J₀ N} (hx : birth x ≤ N) (hy : birth y ≤ N)
    (ha : rep x N = some a) (hb : rep y N = some b) :
    tdist S P₀ x y = S.dist (tower S P₀ N) a b := by
  unfold tdist
  rw [← distAt_stable S P₀ (le_max_left _ _) (le_max_right _ _) (max_le hx hy), distAt_of S P₀ ha hb]

noncomputable instance : PseudoMetricSpace (Tower S P₀) where
  dist := tdist S P₀
  dist_self x := by
    obtain ⟨a, ha⟩ := rep_isSome (le_refl (birth x))
    rw [tdist_eq S P₀ le_rfl le_rfl ha ha, S.dist_self]
  dist_comm x y := by
    obtain ⟨a, ha⟩ := rep_isSome (le_max_left (birth x) (birth y))
    obtain ⟨b, hb⟩ := rep_isSome (le_max_right (birth x) (birth y))
    rw [tdist_eq S P₀ (le_max_left _ _) (le_max_right _ _) ha hb,
      tdist_eq S P₀ (le_max_right _ _) (le_max_left _ _) hb ha, S.dist_comm]
  dist_triangle x y z := by
    have h1 : birth x ≤ birth x + birth y + birth z := by omega
    have h2 : birth y ≤ birth x + birth y + birth z := by omega
    have h3 : birth z ≤ birth x + birth y + birth z := by omega
    obtain ⟨a, ha⟩ := rep_isSome h1
    obtain ⟨b, hb⟩ := rep_isSome h2
    obtain ⟨c, hc⟩ := rep_isSome h3
    rw [tdist_eq S P₀ h1 h3 ha hc, tdist_eq S P₀ h1 h2 ha hb, tdist_eq S P₀ h2 h3 hb hc]
    exact S.triangle _ a b c

theorem dist_tower_eq {N : ℕ} {x y : Tower S P₀} {a b : Iter J₀ N} (hx : birth x ≤ N)
    (hy : birth y ≤ N) (ha : rep x N = some a) (hb : rep y N = some b) :
    dist x y = S.dist (tower S P₀ N) a b :=
  tdist_eq S P₀ hx hy ha hb

/-- 段 0 の者の埋め込み `inl` は距離を保つ。 -/
theorem dist_inl (a b : J₀) :
    dist (show Tower S P₀ from .inl a) (show Tower S P₀ from .inl b) = S.dist P₀ a b :=
  dist_tower_eq S P₀ (N := 0) le_rfl le_rfl rfl rfl

/-- **有限部分集合は 1 つの段に入る**：合併の任意の有限部分集合 `s` に段 `N` と写像
`f : Tower → Iter J₀ N` が在り、`s` の上で距離が一致する。 -/
theorem exists_level (s : Finset (Tower S P₀)) :
    ∃ (N : ℕ) (f : Tower S P₀ → Iter J₀ N),
      ∀ x ∈ s, ∀ y ∈ s, dist x y = S.dist (tower S P₀ N) (f x) (f y) := by
  set M := s.sup birth
  refine ⟨M + 1, fun x => (rep x (M + 1)).getD (newPt M), ?_⟩
  have key : ∀ x ∈ s, birth x ≤ M + 1 ∧ rep x (M + 1) = some ((rep x (M + 1)).getD (newPt M)) := by
    intro x hx
    have hb : birth x ≤ M + 1 := (Finset.le_sup (f := birth) hx).trans (Nat.le_succ _)
    obtain ⟨a, ha⟩ := rep_isSome hb
    exact ⟨hb, by rw [ha]; rfl⟩
  intro x hx y hy
  exact dist_tower_eq S P₀ (key x hx).1 (key y hy).1 (key x hx).2 (key y hy).2

/-! ### 飽和性 -/

/-- **飽和性**：合併の任意の 2 点 `x, y` と有理数の比 `t ∈ [0,1]` に、区間点が合併の中に在る
（`x, y` が同じ代表を持つ場合・距離 0 の場合も含む）。 -/
theorem saturated (x y : Tower S P₀) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : Tower S P₀, IsBetween dist (t : ℝ) p x y := by
  obtain ⟨m, hm⟩ := enum_surjective (J₀ := J₀) (x, y, t)
  set k := max (birth x) (birth y)
  set n := Nat.pair k m
  have hkn : k ≤ n := Nat.left_le_pair k m
  have hx : birth x ≤ n := (le_max_left _ _).trans hkn
  have hy : birth y ≤ n := (le_max_right _ _).trans hkn
  have htask : task (J₀ := J₀) n = (x, y, t) := by
    show enum (Nat.unpair n).2 = _
    rw [Nat.unpair_pair]; exact hm
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) ≤ 1 := by exact_mod_cast h1
  obtain ⟨a, ha⟩ := rep_isSome hx
  obtain ⟨b, hb⟩ := rep_isSome hy
  have hxy : dist x y = S.dist (tower S P₀ n) a b := dist_tower_eq S P₀ hx hy ha hb
  by_cases hab : a = b
  · subst hab
    refine ⟨x, h0', h1', ?_, ?_⟩
    · rw [dist_self, hxy, S.dist_self, mul_zero]
    · rw [hxy, S.dist_self, mul_zero]
  · have hg := (tower_good S P₀ n).2 a b (by rw [htask]; exact ha) (by rw [htask]; exact hb) hab
      (by rw [htask]; exact h0') (by rw [htask]; exact h1')
    rw [htask] at hg
    refine ⟨show Tower S P₀ from .inr n, h0', h1', ?_, ?_⟩
    · rw [dist_tower_eq S P₀ (N := n + 1) (hx.trans (Nat.le_succ _)) le_rfl
        (rep_succ_of_some ha) (rep_new n), hg.1, hxy]
    · rw [dist_tower_eq S P₀ (N := n + 1) le_rfl (hy.trans (Nat.le_succ _))
        (rep_new n) (rep_succ_of_some hb), hg.2, hxy]

/-! ### 有限の性質の持ち上げ -/

/-- 系の全ての値段が `Busemann` なら、合併も `Busemann`。 -/
theorem busemann_tower (hB : S.AllBusemann) : Busemann (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {a, b, c, e, p, q}
  simp (disch := simp) only [IsBetween, hf] at hp hq ⊢
  exact hB _ (tower S P₀ N) (f a) (f b) (f c) (f e) (f p) (f q) t hp hq

/-- 系の全ての値段が `Crossing` なら、合併も `Crossing`。 -/
theorem crossing_tower (hC : S.AllCrossing) : Crossing (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {Xp, Xm, Yp, Ym, p, q, p', q'}
  simp (disch := simp) only [hf]
  exact hC _ (tower S P₀ N) (f Xp) (f Xm) (f Yp) (f Ym) (f p) (f q) (f p') (f q') t u δ ht hu h1 h2

/-- 系が一様な `UniformBetween`（`η` が値段に依らない）を満たすなら、合併も `UniformBetween`。 -/
theorem uniformBetween_tower (hU : S.AllUniformBetween) :
    UniformBetween (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := hU ε hε
  refine ⟨η, hη, ?_⟩
  intro R t a b p q h1 h2 h3 h4
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {a, b, p, q}
  simp (disch := simp) only [IsBetween, hf] at h1 h2 h3 h4 ⊢
  exact h _ (tower S P₀ N) R t (f a) (f b) (f p) (f q) h1 h2 h3 h4

/-! ### 距離空間（距離 0 の点を同一視した商） -/

/-- 商 `SeparationQuotient (Tower S P₀)` は距離空間（Mathlib の既存の instance）。 -/
noncomputable example : MetricSpace (SeparationQuotient (Tower S P₀)) := inferInstance

/-- 商でも飽和性。 -/
theorem saturated_quot (x y : SeparationQuotient (Tower S P₀)) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : SeparationQuotient (Tower S P₀), IsBetween dist (t : ℝ) p x y := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨p, hp⟩ := saturated S P₀ x y t h0 h1
  refine ⟨SeparationQuotient.mk p, ?_⟩
  simpa only [IsBetween, SeparationQuotient.dist_mk] using hp

theorem busemann_quot (hB : S.AllBusemann) :
    Busemann (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk c
  obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk e
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  simp only [IsBetween, SeparationQuotient.dist_mk] at hp hq ⊢
  exact busemann_tower S P₀ hB a b c e p q t hp hq

theorem crossing_quot (hC : S.AllCrossing) :
    Crossing (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨Xp, rfl⟩ := SeparationQuotient.surjective_mk Xp
  obtain ⟨Xm, rfl⟩ := SeparationQuotient.surjective_mk Xm
  obtain ⟨Yp, rfl⟩ := SeparationQuotient.surjective_mk Yp
  obtain ⟨Ym, rfl⟩ := SeparationQuotient.surjective_mk Ym
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨p', rfl⟩ := SeparationQuotient.surjective_mk p'
  obtain ⟨q', rfl⟩ := SeparationQuotient.surjective_mk q'
  simp only [SeparationQuotient.dist_mk]
  exact crossing_tower S P₀ hC Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2

theorem uniformBetween_quot (hU : S.AllUniformBetween) :
    UniformBetween (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniformBetween_tower S P₀ hU ε hε
  refine ⟨η, hη, ?_⟩
  intro R t a b p q h1 h2 h3 h4
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  simp only [IsBetween, SeparationQuotient.dist_mk] at h1 h2 h3 h4 ⊢
  exact h R t a b p q h1 h2 h3 h4

end Tower

/-! ## 4. 実体：Euclid の空間の有限の点の配置の系 -/

section Euclid

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem isBetween_eq_lineMap {t : ℝ} {p a b : F} (h : IsBetween dist t p a b) :
    p = AffineMap.lineMap a b t :=
  eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h.2.2.1 h.2.2.2

theorem busemann_inner : Busemann (dist : F → F → ℝ) := by
  intro a b c e p q t hp hq
  rw [isBetween_eq_lineMap hp, isBetween_eq_lineMap hq, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : (1 - t) • a + t • b - ((1 - t) • c + t • e) = (1 - t) • (a - c) + t • (b - e) := by
    simp only [smul_sub]; abel
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.1]), Real.norm_of_nonneg hp.1]

private lemma dir_exists (v : F) : ∃ a : F, ‖a‖ ≤ 1 ∧ ⟪a, v⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp, by simp [hv]⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]

private lemma cut_bound {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (Xp Xm Yp Ym p q : F)
    {t u r : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hr : ‖t • a + u • b‖ ≤ r) :
    t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ ≤
      t * (dist Xp p + dist Xm q) + u * (dist Yp p + dist Ym q) + r * dist p q := by
  have key : ∀ (c : F), ‖c‖ ≤ 1 → ∀ v : F, ⟪c, v⟫ ≤ ‖v‖ := fun c hc v =>
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have h1 : ⟪a, Xp - p⟫ ≤ dist Xp p := by rw [dist_eq_norm]; exact key a ha _
  have h2 : ⟪a, q - Xm⟫ ≤ dist Xm q := by rw [dist_comm, dist_eq_norm]; exact key a ha _
  have h3 : ⟪b, Yp - p⟫ ≤ dist Yp p := by rw [dist_eq_norm]; exact key b hb _
  have h4 : ⟪b, q - Ym⟫ ≤ dist Ym q := by rw [dist_comm, dist_eq_norm]; exact key b hb _
  have h5 : ⟪t • a + u • b, p - q⟫ ≤ r * dist p q := by
    rw [dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hid : t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ =
      t * (⟪a, Xp - p⟫ + ⟪a, q - Xm⟫) + u * (⟪b, Yp - p⟫ + ⟪b, q - Ym⟫) +
        ⟪t • a + u • b, p - q⟫ := by
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left]
    ring
  rw [hid]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ht
  have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hu
  linarith

theorem crossing_inner : Crossing (dist : F → F → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu _ _
  obtain ⟨a, ha, ha'⟩ := dir_exists (Xp - Xm)
  obtain ⟨b, hb, hb'⟩ := dir_exists (Yp - Ym)
  have hL : t * dist Xp Xm + u * dist Yp Ym = t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ := by
    rw [ha', hb', dist_eq_norm, dist_eq_norm]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have hta := mul_le_mul_of_nonneg_left ha2 (sq_nonneg t)
  have hub := mul_le_mul_of_nonneg_left hb2 (sq_nonneg u)
  have hplus : ‖t • a + u • b‖ ^ 2 ≤ t ^ 2 + u ^ 2 + 2 * t * u * ⟪a, b⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le]
    nlinarith
  have hminus : ‖t • a + u • (-b)‖ ^ 2 ≤ t ^ 2 + u ^ 2 - 2 * t * u * ⟪a, b⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le, norm_neg, inner_neg_right]
    nlinarith
  rw [hL]
  rcases le_total (2 * t * u * ⟪a, b⟫) δ with hδ | hδ
  · apply le_max_of_le_left
    refine cut_bound ha hb Xp Xm Yp Ym p q ht.le hu.le ?_
    rw [← Real.sqrt_sq (norm_nonneg (t • a + u • b))]
    exact Real.sqrt_le_sqrt (by linarith)
  · apply le_max_of_le_right
    have hnb : ‖-b‖ ≤ 1 := by rwa [norm_neg]
    have := cut_bound ha hnb Xp Xm Ym Yp p' q' ht.le hu.le (r := √(t ^ 2 + u ^ 2 - δ)) (by
      rw [← Real.sqrt_sq (norm_nonneg (t • a + u • (-b)))]
      exact Real.sqrt_le_sqrt (by linarith))
    have e : ⟪-b, Ym - Yp⟫ = ⟪b, Yp - Ym⟫ := by
      rw [inner_neg_left, show Ym - Yp = -(Yp - Ym) by abel, inner_neg_right, neg_neg]
    rw [e] at this
    exact this

theorem uniformBetween_inner : UniformBetween (dist : F → F → ℝ) := by
  intro ε hε
  refine ⟨min 1 (ε ^ 2 / 2), by positivity, ?_⟩
  intro R t a b p q hR hp h1 h2
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (ε ^ 2 / 2) := ⟨_, rfl⟩
  rw [← hη] at h1 h2
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ ε ^ 2 / 2 := by rw [hη]; exact min_le_right _ _
  have hη0 : 0 < η := by rw [hη]; positivity
  have ht0 := hp.1
  have ht1 : 0 ≤ 1 - t := by linarith [hp.2.1]
  have hR0 : 0 ≤ R := dist_nonneg.trans hR
  have id1 : dist p q ^ 2 =
      (1 - t) * dist a q ^ 2 + t * dist q b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
    have conv : ∀ v w : F, ‖(1 - t) • v + t • w‖ ^ 2 =
        (1 - t) * ‖v‖ ^ 2 + t * ‖w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 := by
      intro v w
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h := conv (a - q) (b - q)
    rw [show (1 - t) • (a - q) + t • (b - q) = (1 - t) • a + t • b - q by module,
      show a - q - (b - q) = a - b by abel] at h
    rw [isBetween_eq_lineMap hp, AffineMap.lineMap_apply_module, dist_comm q b, dist_eq_norm,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
  have L0 : 0 ≤ dist a b := dist_nonneg
  set L := dist a b
  have s1 : dist a q ^ 2 ≤ (t * L + η * R) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have s2 : dist q b ^ 2 ≤ ((1 - t) * L + η * R) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have s3 := mul_le_mul_of_nonneg_left s1 ht1
  have s4 := mul_le_mul_of_nonneg_left s2 ht0
  have e : (1 - t) * (t * L + η * R) ^ 2 + t * ((1 - t) * L + η * R) ^ 2 - t * (1 - t) * L ^ 2 =
      4 * (t * (1 - t)) * (η * R * L) + (η * R) ^ 2 := by ring
  have s5 : 4 * (t * (1 - t)) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have s6 : 4 * (t * (1 - t)) * (η * R * L) ≤ η * R * R :=
    (mul_le_of_le_one_left (by positivity) s5).trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have s7 : (η * R) ^ 2 ≤ η * R * R := by
    have : η * (η * R ^ 2) ≤ 1 * (η * R ^ 2) := mul_le_mul_of_nonneg_right hη1 (by positivity)
    nlinarith
  have s8 : 2 * η * R ^ 2 ≤ ε ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, id1]
  nlinarith

/-- 実体：`EuclideanSpace ℝ (Fin k)` の中の有限個の点の配置の系。値段は配置 `J → ℝ^k`、
延長は 1 点を足すこと（古い点はそのまま）、区間点の延長は線分の上の点 `lineMap`。 -/
noncomputable def euclidSys (k : ℕ) : Sys where
  Obj J _ _ := J → EuclideanSpace ℝ (Fin k)
  dist P a b := dist (P a) (P b)
  dist_self P a := dist_self _
  dist_comm P a b := dist_comm _ _
  dist_nonneg P a b := dist_nonneg
  dist_triangle P a b c _ _ _ := dist_triangle _ _ _
  Ext P' P := ∀ a, P' (some a) = P a
  ext_dist h a b := by simp only [h]
  exists_ext P := ⟨fun o => o.elim 0 P, fun _ => rfl⟩
  between P x y _ t h0 h1 := ⟨fun o => o.elim (AffineMap.lineMap (P x) (P y) t) P, fun _ => rfl,
    by simp only [Option.elim]; rw [dist_left_lineMap, Real.norm_of_nonneg h0],
    by simp only [Option.elim]; rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]⟩

theorem euclidSys_busemann (k : ℕ) : (euclidSys k).AllBusemann :=
  fun _ _ _ P a b c e p q t hp hq => busemann_inner (P a) (P b) (P c) (P e) (P p) (P q) t hp hq

theorem euclidSys_crossing (k : ℕ) : (euclidSys k).AllCrossing :=
  fun _ _ _ P Xp Xm Yp Ym p q p' q' => crossing_inner (P Xp) (P Xm) (P Yp) (P Ym) (P p) (P q)
    (P p') (P q')

theorem euclidSys_uniformBetween (k : ℕ) : (euclidSys k).AllUniformBetween := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniformBetween_inner (F := EuclideanSpace ℝ (Fin k)) ε hε
  exact ⟨η, hη, fun _ _ _ P R t a b p q => h R t (P a) (P b) (P p) (P q)⟩

variable {k : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (P₀ : J₀ → EuclideanSpace ℝ (Fin k))

/-- Euclid の系の塔の合併の点の、ℝ^k の中の位置（生まれた段での位置）。 -/
noncomputable def place (x : Tower (euclidSys k) P₀) : EuclideanSpace ℝ (Fin k) :=
  ((rep x (birth x)).map (tower (euclidSys k) P₀ (birth x))).getD 0

theorem place_eq (x : Tower (euclidSys k) P₀) {N : ℕ} (hN : birth x ≤ N) :
    ∀ {a : Iter J₀ N}, rep x N = some a → tower (euclidSys k) P₀ N a = place P₀ x := by
  induction N, hN using Nat.le_induction with
  | base => intro a ha; simp only [place, ha, Option.map_some, Option.getD_some]
  | succ N hN ih =>
    intro a ha
    obtain ⟨a0, ha0⟩ := rep_isSome hN
    rw [rep_succ_of_some ha0] at ha
    cases Option.some_injective _ ha
    rw [← ih ha0]
    exact tower_ext (euclidSys k) P₀ N a0

/-- **合併は ℝ^k の可算部分集合に等長**：位置の写像 `place` は距離を保ち、像は可算。 -/
theorem euclid_tower_isometric :
    (∀ x y : Tower (euclidSys k) P₀, dist x y = dist (place P₀ x) (place P₀ y)) ∧
      (Set.range (place P₀)).Countable := by
  refine ⟨fun x y => ?_, Set.countable_range _⟩
  obtain ⟨a, ha⟩ := rep_isSome (le_max_left (birth x) (birth y))
  obtain ⟨b, hb⟩ := rep_isSome (le_max_right (birth x) (birth y))
  rw [dist_tower_eq (euclidSys k) P₀ (le_max_left _ _) (le_max_right _ _) ha hb,
    ← place_eq P₀ x (le_max_left _ _) ha, ← place_eq P₀ y (le_max_right _ _) hb]
  rfl

/-- まとめ（空でないこと）：Euclid の系の塔の合併は、段 0 の配置を等長に含み、有理数の比で飽和し、
`Busemann`・`Crossing`・`UniformBetween` を満たし、ℝ^k の可算部分集合に等長。 -/
theorem euclid_tower_summary :
    (∀ a b : J₀, dist (show Tower (euclidSys k) P₀ from .inl a) (show Tower (euclidSys k) P₀ from .inl b) =
        dist (P₀ a) (P₀ b)) ∧
    (∀ (x y : Tower (euclidSys k) P₀) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p x y) ∧
    Busemann (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    Crossing (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    UniformBetween (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    (∀ x y : Tower (euclidSys k) P₀, dist x y = dist (place P₀ x) (place P₀ y)) ∧
    (Set.range (place P₀)).Countable :=
  ⟨dist_inl (euclidSys k) P₀, saturated (euclidSys k) P₀,
    busemann_tower (euclidSys k) P₀ (euclidSys_busemann k),
    crossing_tower (euclidSys k) P₀ (euclidSys_crossing k),
    uniformBetween_tower (euclidSys k) P₀ (euclidSys_uniformBetween k),
    (euclid_tower_isometric P₀).1, (euclid_tower_isometric P₀).2⟩

end Euclid

end DIMENTION.TowerMetric
