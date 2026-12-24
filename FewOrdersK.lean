import Mathlib

/-!
# 少ない並べ方の族（README (ix) の (c)）・核心の補題の k 次元の担当

核心の補題：一様な並べ方で、‖a_v‖ ≤ 1・総和 0 の任意の a について、途中和がすべて K 以下になる
確率が θ^d / poly(d) 以上（θ > 1/2、K は k だけで決まる）。

## このファイルで示したこと（Lean）

* 次元によらない数え上げの骨組み（`potential_count`・`count_of_potential`）：途中までの集合 R
  （先頭の頂点の集合）の上の関数 Φ が
  - Φ ∅ ≤ 1、
  - ‖Σ_R a‖ > B なら Φ R ≤ 0、
  - ‖Σ_R a‖ ≤ B なら c·|R|·Φ R ≤ Σ_{v∈R} Φ (R ∖ v)
  を満たせば、途中和がすべて B 以下の並べ方は c^d·d!·Φ(全体) 個以上ある。
  並べ方は先頭の集合の列として後ろから一つずつ外していく（`goodCount_step`）。
* 1 次元（k = 1）の核心の補題（`oneDim_count`・`oneDim_core`）：台形の関数
  φ(x) = min(1, (K − |x|)/w) を Φ(R) = φ(Σ_R a) として使う。w > 2、K ≥ w + 2 なら
  確率 ≥ ((w−2)/(w−1))^d。K = 6（w = 4）で θ = 2/3。K を大きくすると θ = (K−4)/(K−3) → 1。
  斜面では φ が一次式で、残りの平均 Σ_R a/|R| が境界から内向きなので損がない。損は台の縁
  （φ ≥ (w−1)/w の所）だけで、そこでは相対的に小さい。
* k ≥ 2 での障害（`no_position_potential`・`no_position_potential_finrank`）：内積空間で
  次元 ≥ 2 なら、位置 x = Σ_R a だけで決まる関数 φ で上の 3 条件（すべての有限個の歩みについて）を
  満たし、どこかで正になるものは無い（c > 0）。証明：x に直交する単位ベクトル e を取り、
  歩み x/(2n) ± (ε/2)e を半分ずつ置くと、どちらを外しても ‖x‖² が ε²/8 以上増える。これを
  繰り返すと φ > 0 の点が ‖x‖ ≤ B の外へ出る。

## 私の計算（Lean にしていない）

* `no_position_potential` の仮定 hstep は「すべての有限個の歩み」についてだが、核心の補題を
  すべての a について示す方法としては、どの歩みの組も十分大きい d の配置の先頭の集合として
  現れる（残りに −x を長さ 1 以下の断片に分けて足す）ので、同じことを要求することになる。
  したがって k ≥ 2 では、Φ は先頭の集合 R の中身（残りの分布）に依存しなければならない。
  ノルムが内積のノルムでなくても、有限次元ではノルムが同値なので、歩みの半径 ε と範囲 B を
  取り直して同じ結論になる。
* 時刻 |R| にも依存してよい φ_r(x) でも、奇数個のときは (1,1,−2) 型の接線成分を使えば
  同じ議論で d ≫ B² のとき不可能になる（Lean にしたのは時刻によらない版）。
* 一次元の台形の関数が k 次元で使えない理由：多面体の範囲では角で、滑らかな範囲では曲率で、
  境界の近く（φ が小さい所）に加法的な損が出る。座標ごとの積・和・最小値のどれでも、
  座標の間の相関（E[a_1 a_2] など）か、台の縁の損と他の座標の歩みの相関が残る。

## 見立て（証明していない）

* 位置だけの関数がだめなのは「相手が各時点で歩みの分布を選べる」場合の値と同じだから。実際の
  過程では残りの分布 ν_R は全体の分布からゆっくりしか変わらない（1 個外すと全変動で O(1/r)）。
  Φ(R) を「歩みの分布 ν_R − 平均 で中心化した、殺されるランダムウォークの主固有関数」に取れば、
  固有値は K が大きいと 1 に近く、1 段ごとの摂動の損は 1 − O(1/r) で、積は d^{−O(1)}
  （多項式の損は few_orders_of_net に吸収される）。ここで要るのは、固有関数の比の境界まで一様な
  摂動評価（境界 Harnack 型）と、平均を引いたことによる縮み x ↦ (1 − 1/r)x で固有関数が減らない
  こと（星形の単調性）。どちらも未証明。
* 数値（CPU、格子 1/m 刻みで相手が平均 0 の歩みを選ぶ二次元 ℓ∞ の遊び、K = 12）：
  m = 1, 2, 3, 4, 5 で底は 0.957, 0.842, 0.644, 0.553, 0（m = 5 では有限時間で必ず外に出される）。
  格子が細かいほど相手は接線方向の歩みを作れて、上の障害どおりになる。
* K = O(log d) を許しても状況は同じ（障害は B によらず d ≫ B² で働く）。K ≳ √d なら斜面の
  ドリフト ‖x‖/r が曲率の損 1/(2‖x‖) に勝ち、ユークリッドの台形の関数がそのまま通る
  （d ≤ 2(K − w)² の範囲。私の計算）が、ランダムな並べ方の途中和の最大は √d 程度なので
  これは自明に近い。

既知との照合：台形の関数で途中和の確率を下から抑える議論は、ポテンシャル（優調和関数）による
生存確率の下界の標準的な型を自分の言葉で書いたもの。接線方向の歩みで半径が決定的に増える議論は
「マルチンゲールは有界な滑らかな凸集合に留まれない」型の標準的な観察。
写し：`prefixSum`・`GoodOrder` は FewOrders.lean の `DIMENTION.FewOrders.prefixSum`・
`DIMENTION.FewOrders.GoodOrder` の写し（同じ定義）。FewOrders.lean は import しない。
原典にない限定：頂点の型 V は決定可能な等号を持つ型、ベクトルの型 E は半ノルム群。
-/

namespace DIMENTION.FewOrdersK

open Finset

section copy

variable {E : Type*} [SeminormedAddCommGroup E]

/-- 写し（FewOrders.lean の `DIMENTION.FewOrders.prefixSum`）：並べ方 σ の先頭 j 個の和。 -/
def prefixSum {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (j : ℕ) : E :=
  ∑ i ∈ univ.filter (fun i : Fin d => i.val < j), a (σ i)

/-- 写し（FewOrders.lean の `DIMENTION.FewOrders.GoodOrder`）：途中和がすべて B 以下。 -/
def GoodOrder {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (B : ℝ) : Prop :=
  ∀ j : ℕ, ‖prefixSum a σ j‖ ≤ B

end copy

section lists

variable {V : Type*} [DecidableEq V] {E : Type*} [SeminormedAddCommGroup E]

/-- R の並べ方（R の元をちょうど一度ずつ並べた並び）全体。 -/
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

/-- 並び l の途中和がすべて B 以下。 -/
def GoodList (a : V → E) (B : ℝ) (l : List V) : Prop :=
  ∀ j : ℕ, ‖((l.take j).map a).sum‖ ≤ B

open Classical in
/-- R の並べ方のうち、途中和がすべて B 以下のものの個数。 -/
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
/-- 後ろから一つ外す：‖Σ_R a‖ ≤ B なら、R の良い並べ方は、最後の頂点 v ごとに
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

/-- 数え上げの骨組み：Φ が 3 条件を満たせば、R の良い並べ方は c^|R|·|R|!·Φ R 個以上。 -/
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
/-- 並べ方（並び）から置換へ：全体の良い並べ方の個数は、良い置換の個数以下。 -/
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
/-- 数え上げの骨組み（置換の形）：Φ が 3 条件を満たせば、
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

/-- 台形の関数 φ(x) = min(1, (K − |x|)/w)。 -/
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

/-- 1 段の不等式（1 次元）：|b_u| ≤ 1、x = Σ b_u、|x| ≤ K なら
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
/-- 1 次元の核心の補題：|a_v| ≤ 1・総和 0、w > 2、K ≥ w + 2 なら、途中和がすべて K 以下の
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
/-- 例：K = 6（w = 4）で確率 ≥ (2/3)^d。θ = 2/3 > 1/2。 -/
theorem oneDim_core {d : ℕ} (a : Fin d → ℝ) (ha : ∀ v, |a v| ≤ 1) (hsum : ∑ v, a v = 0) :
    (2 / 3 : ℝ) ^ d * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ 6).card : ℝ) := by
  have := oneDim_count a ha hsum 6 4 (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

end oneDim

section obstruction

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_sq_smul_add_smul (x e : F) (he : ‖e‖ = 1) (h : inner ℝ x e = 0) (α β : ℝ) :
    ‖α • x + β • e‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul, he,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- 障害の 1 段：φ(x) > 0 なら、φ(y) ≥ c·φ(x) で ‖y‖² ≥ ‖x‖² + ε²/8 の y がある。 -/
theorem obstruction_step (hperp : ∀ x : F, ∃ e : F, ‖e‖ = 1 ∧ inner ℝ x e = 0)
    (B ε c : ℝ) (hε : 0 < ε) (φ : F → ℝ)
    (hout : ∀ x, 0 < φ x → ‖x‖ ≤ B)
    (hstep : ∀ (ι : Type) [Fintype ι] (b : ι → F) (x : F), (∀ u, ‖b u‖ ≤ ε) →
      ∑ u, b u = x → 0 < φ x → c * Fintype.card ι * φ x ≤ ∑ u, φ (x - b u))
    (x : F) (hx : 0 < φ x) : ∃ y, c * φ x ≤ φ y ∧ ‖x‖ ^ 2 + ε ^ 2 / 8 ≤ ‖y‖ ^ 2 := by
  have hxB := hout x hx
  have hB : 0 ≤ B := (norm_nonneg x).trans hxB
  obtain ⟨e, he, hxe⟩ := hperp x
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * B ^ 2 / ε ^ 2 + B / ε + 1)
  have hA : 0 ≤ 8 * B ^ 2 / ε ^ 2 := by positivity
  have hA' : 0 ≤ B / ε := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have h2n : (2 * n : ℝ) ≠ 0 := by positivity
  let b : Bool × Fin n → F := fun p =>
    (1 / (2 * n : ℝ)) • x + (if p.1 then ε / 2 else -(ε / 2)) • e
  have hsum : ∑ p, b p = x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [b, if_true, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_add]
    have : (1 / (2 * n : ℝ)) • x + (ε / 2) • e + ((1 / (2 * n : ℝ)) • x + (-(ε / 2)) • e)
        = (1 / (n : ℝ)) • x := by
      rw [neg_smul]
      have : (1 / (n : ℝ)) = 1 / (2 * n) + 1 / (2 * n) := by field_simp; ring
      rw [this, add_smul]; abel
    rw [this, smul_smul, mul_one_div_cancel hnpos.ne', one_smul]
  have hb : ∀ p, ‖b p‖ ≤ ε := by
    intro p
    have h1 : ‖(1 / (2 * n : ℝ)) • x‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : B ≤ n * ε := by
        have := (div_le_iff₀ hε).1 (show B / ε ≤ n by linarith); linarith
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : ‖(if p.1 then ε / 2 else -(ε / 2)) • e‖ = ε / 2 := by
      rw [norm_smul, he, mul_one]; split_ifs <;> simp [abs_of_pos hε]
    calc ‖b p‖ ≤ ‖(1 / (2 * n : ℝ)) • x‖ + ‖(if p.1 then ε / 2 else -(ε / 2)) • e‖ :=
          norm_add_le _ _
      _ ≤ ε := by rw [h2]; linarith
  have hst := hstep (Bool × Fin n) b x hb hsum hx
  have h' : ∑ _p : Bool × Fin n, c * φ x ≤ ∑ p, φ (x - b p) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_le_of_sum_le ⟨(true, ⟨0, hn0⟩), Finset.mem_univ _⟩ h'
  refine ⟨x - b p, hp, ?_⟩
  have hrepr : x - b p = (1 - 1 / (2 * n : ℝ)) • x + (-(if p.1 then ε / 2 else -(ε / 2))) • e := by
    simp only [b, sub_smul, one_smul, neg_smul]; abel
  rw [hrepr, norm_sq_smul_add_smul x e he hxe]
  have hsq : (-(if p.1 then ε / 2 else -(ε / 2))) ^ 2 = ε ^ 2 / 4 := by
    split_ifs <;> ring
  rw [hsq]
  have hxB2 : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxB 2
  have hBn : B ^ 2 / n ≤ ε ^ 2 / 8 := by
    rw [div_le_iff₀ hnpos]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1
      (show 8 * B ^ 2 / ε ^ 2 ≤ n by linarith)
    nlinarith
  have hxn : ‖x‖ ^ 2 / n ≤ ε ^ 2 / 8 :=
    (div_le_div_of_nonneg_right hxB2 hnpos.le).trans hBn
  have hsqge : 1 - 1 / (n : ℝ) ≤ (1 - 1 / (2 * n : ℝ)) ^ 2 := by
    have : (1 - 1 / (2 * n : ℝ)) ^ 2 = 1 - 1 / (n : ℝ) + (1 / (2 * n)) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1 / (2 * n : ℝ))]
  have : (1 - 1 / (n : ℝ)) * ‖x‖ ^ 2 ≤ (1 - 1 / (2 * n : ℝ)) ^ 2 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hsqge (sq_nonneg _)
  have e2 : (1 - 1 / (n : ℝ)) * ‖x‖ ^ 2 = ‖x‖ ^ 2 - ‖x‖ ^ 2 / n := by ring
  linarith

/-- 障害（k ≥ 2）：直交する単位ベクトルがいつも取れる内積空間では、位置だけで決まる関数 φ で、
φ > 0 の所が ‖x‖ ≤ B に収まり、すべての有限個の歩み（‖b_u‖ ≤ ε、Σ b_u = x）について
c·(個数)·φ(x) ≤ Σ_u φ(x − b_u) を満たすもの（c > 0）は、どこでも φ ≤ 0。 -/
theorem no_position_potential (hperp : ∀ x : F, ∃ e : F, ‖e‖ = 1 ∧ inner ℝ x e = 0)
    (B ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (φ : F → ℝ)
    (hout : ∀ x, 0 < φ x → ‖x‖ ≤ B)
    (hstep : ∀ (ι : Type) [Fintype ι] (b : ι → F) (x : F), (∀ u, ‖b u‖ ≤ ε) →
      ∑ u, b u = x → 0 < φ x → c * Fintype.card ι * φ x ≤ ∑ u, φ (x - b u))
    (x : F) : φ x ≤ 0 := by
  by_contra hx
  push Not at hx
  have key : ∀ m : ℕ, ∃ y, c ^ m * φ x ≤ φ y ∧ ‖x‖ ^ 2 + m * (ε ^ 2 / 8) ≤ ‖y‖ ^ 2 := by
    intro m
    induction m with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨y, hy1, hy2⟩ := ih
      have hy : 0 < φ y := lt_of_lt_of_le (by positivity) hy1
      obtain ⟨z, hz1, hz2⟩ := obstruction_step hperp B ε c hε φ hout hstep y hy
      refine ⟨z, ?_, ?_⟩
      · calc c ^ (m + 1) * φ x = c * (c ^ m * φ x) := by ring
          _ ≤ c * φ y := mul_le_mul_of_nonneg_left hy1 hc.le
          _ ≤ φ z := hz1
      · push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * B ^ 2 / ε ^ 2)
  obtain ⟨y, hy1, hy2⟩ := key m
  have hy : 0 < φ y := lt_of_lt_of_le (by positivity) hy1
  have hyB := hout y hy
  have hyB2 : ‖y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyB 2
  have hm' : B ^ 2 < m * (ε ^ 2 / 8) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 hm
    nlinarith
  nlinarith [sq_nonneg ‖x‖]

/-- 次元 ≥ 2 の有限次元内積空間では、どの x にも直交する単位ベクトルがある。 -/
theorem exists_unit_perp [FiniteDimensional ℝ F] (h : 2 ≤ Module.finrank ℝ F) (x : F) :
    ∃ e : F, ‖e‖ = 1 ∧ inner ℝ x e = 0 := by
  have h1 : Module.finrank ℝ (ℝ ∙ x) ≤ 1 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x} : Finset F)
    simp only [Finset.coe_singleton, Finset.card_singleton] at this
    exact this
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  have hW : (ℝ ∙ x)ᗮ ≠ ⊥ := by
    intro hb
    have : Module.finrank ℝ ((ℝ ∙ x)ᗮ : Submodule ℝ F) = 0 := by rw [hb]; simp
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv, mul_zero]

/-- 障害（有限次元・次元 ≥ 2 の版）。 -/
theorem no_position_potential_finrank [FiniteDimensional ℝ F] (hdim : 2 ≤ Module.finrank ℝ F)
    (B ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) (φ : F → ℝ)
    (hout : ∀ x, 0 < φ x → ‖x‖ ≤ B)
    (hstep : ∀ (ι : Type) [Fintype ι] (b : ι → F) (x : F), (∀ u, ‖b u‖ ≤ ε) →
      ∑ u, b u = x → 0 < φ x → c * Fintype.card ι * φ x ≤ ∑ u, φ (x - b u))
    (x : F) : φ x ≤ 0 :=
  no_position_potential (exists_unit_perp hdim) B ε c hε hc φ hout hstep x

end obstruction

end DIMENTION.FewOrdersK
