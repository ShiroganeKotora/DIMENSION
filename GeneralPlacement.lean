import Mathlib

/-!
# 一般の配置でも、二点で供給する節約の速さは ‖a_C(p)‖ で止まる

出典の文脈：Paths, trees and grids separate Valiant's hierarchy（openai/math、2026-11-24）
cuts.tex「Fixed terminals and movable supply sites」、式 (cut)・(move) と Lemma (One cut per summand)。
原典は辺ごとに ℝ^e の直交軸を使い、両端を ±(単位ベクトル) に置く。ここでは各辺の両端を
内積空間の任意の点 `x e`, `y e` に置く一般の配置を扱う（私の問い・私の組み立て）。

記号：切断 C の側の端点を点 z で、残りの端点を点 z0 で供給する。そのとき端点へ送る線の長さの
和は B_C(z) + B_{C^c}(z0)、グラフテンソルの値段（/ log q）は P0 = Σ ‖x e − y e‖。
点 p と、各端点での「距離関数の劣勾配」`gx e`, `gy e` が総和 0 で与えられたとき
（p が端点までの距離の和 B の最小点ならそうとれる）、どの C、どの z, z0 についても
  P0 − (B_C(z) + B_{C^c}(z0)) ≤ ‖g_C‖ · ‖z − z0‖
が成り立つ（`two_site_saving_le`）。g_C は C の側の端点の劣勾配の和で、頂点ごとに足した
ベクトル（長さ ≤ 次数、総和 0）の C 上の和になる。したがって rank の線の値 log R / log q が
‖g_C‖ 以上なら、この切断での二点供給は値段 P0 を下回れない（`two_site_cost_ge`）。

原典にない限定：
* 二点・多点の定理は総和 0 の劣勾配を仮定 `hsum` として受け取る。p が B の最小点なら
  そうとれることは、2026-12-23 に `exists_zero_sum_subgrad`／`exists_edge_subgrad` で示した
  （凸解析の一般論は使わず、−U 方向の増え方の比較で直接）。端点が p に重ならない場合の
  劣勾配が単位ベクトル (p − x)/‖p − x‖ であることは `unit_subgrad`。
* Steinitz の性質は `SteinitzChain F c`（並べ方を入れ子の鎖 C m で表し、途中和 ≤ cΔ）として
  定式化する。有限次元の実ノルム空間で c = finrank とできることは (viii) で証明した
  （`steinitzChain_finrank`、Grinberg–Sevastyanov 1980 の筋を自分の言葉で）。1 次元（c = 1）は
  `steinitzChain_real`。低次元の否定の `_fin` 版（`lowdim_two_site_cost_ge_fin` ほか）は
  Steinitz・最小点の仮定なし。仮定 hSt つきの元の定理は、c を finrank より小さくとれる場合
  （ユークリッドで √k 程度に下げられるかは未解決の問い、というのは私の記憶で未確認）のために残す。
  最小点の存在は有限次元で `exists_min_sum_dist`／`exists_edge_min`、hmin を外した版は `_noMin`。
  宇宙：`SteinitzChain.{w, v}` の W の宇宙 w は任意、否定の定理では頂点の型 V の宇宙に合わせる。
* 低次元での否定（`lowdim_two_site_cost_ge`・`lowdim_multi_site_cost_ge`）の定式化の限定：
  次数は「s e = v の辺の数 + t e = v の辺の数 ≤ Δ」で数える。木の切断は「頂点に引き戻すと
  鎖の区間 C n \ C m」という仮定で与える（根の側の帰りがけ順の区間で部分木を作る、という
  組み立て自体は Lean にしていない）。示すのは「この方法（劣勾配で下から押さえる rank の線の
  供給）では安くならない」ことだけで、項の rank が本当にそれだけ低くできる回路が存在するかは
  扱わない。格子の釣り合った切断が |∂C| ≳ r をもつこと（辺の等周不等式）は Lean にしていない。
* 前半で扱うのは「一つの切断で rank 分解し、両側をそれぞれ一点から供給する」原典の方式。
  三点以上から木 T の rank の線でつなぐ方式は後半（`multi_site_saving_le`、原典にない拡張）。
  木は「各辺が定める切断 D k と差ベクトル d k で道が分解できる」という仮定 `hdec` で与え、
  木であること自体（連結・閉路なし）は Lean で要求していない（不等式には不要）。
  各辺の rank の線の値段を ρ k‖d k‖ とする扱いは原典の二点の場合からの私の類推。
* (vii) の追記（`lowdim_tree_cost_ge` ほか）の限定：木は順序木 `LTree` で、節点一つに頂点一つ
  （位置の番号）を載せる。木の形 τ は「位置 0..N−1 で帰りがけ順に番号づけされている」
  （`postorder τ = finRange N`）という仮定で受け取る。帰りがけ順に重複がなく長さ N のどの形も
  そう番号づけできることは `LTree.exists_relabel_finRange`／`LTree.relabel_sub_transfer` で示し、
  この仮定を外した任意の形の木の版が `lowdim_anytree_cost_ge`／`lowdim_anytree_cost_ge_fin`
  （帰りがけ順に重複がない、つまり節点一つにラベル一つ、という仮定は残る）。辺 k の切断は「ある部分木 u を σ で貼った頂点集合」として与える（u と辺の対応、
  一つの供給点に複数の頂点を載せる粗い木は扱わず、後者は `lowdim_multi_site_cost_ge` の一般形）。
  強い読みの族の数は、木の形を固定して N! 個（`tree_family_card`）で、原典の Lemma の文面
  （高々 2^d 個の和）を超える。原典の証明で個数が効く罰金 δ(S) log L が N! 個を吸収できることは
  私の計算で、Lean にしていない。原典の Lemma の木への拡張そのものも原典にない（私の組み立て）。
-/

namespace DIMENTION

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 端点 x が p に重ならなければ、単位ベクトル (p − x)/‖p − x‖ は距離 ‖· − x‖ の p での劣勾配。 -/
theorem unit_subgrad (p x z : F) (hpx : p ≠ x) :
    ‖p - x‖ + ⟪‖p - x‖⁻¹ • (p - x), z - p⟫ ≤ ‖z - x‖ := by
  have hn : 0 < ‖p - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpx)
  have hzp : z - p = (z - x) - (p - x) := by abel
  have hcs : ⟪p - x, z - x⟫ ≤ ‖p - x‖ * ‖z - x‖ := real_inner_le_norm _ _
  rw [real_inner_smul_left, hzp, inner_sub_right, real_inner_self_eq_norm_sq]
  have : ‖p - x‖⁻¹ * (⟪p - x, z - x⟫ - ‖p - x‖ ^ 2) ≤ ‖z - x‖ - ‖p - x‖ := by
    rw [inv_mul_le_iff₀ hn]
    nlinarith
  linarith

/-- 端点が p に重なるときは、長さ 1 以下のどのベクトルも劣勾配。 -/
theorem ball_subgrad (p z g : F) (hg : ‖g‖ ≤ 1) :
    ‖p - p‖ + ⟪g, z - p⟫ ≤ ‖z - p‖ := by
  have h1 : ⟪g, z - p⟫ ≤ ‖g‖ * ‖z - p‖ := real_inner_le_norm _ _
  have h2 : ‖g‖ * ‖z - p‖ ≤ ‖z - p‖ := by
    have := norm_nonneg (z - p)
    nlinarith
  simp only [sub_self, norm_zero, zero_add]
  linarith

variable {ι V : Type*} [Fintype ι] [DecidableEq V]

/-- 二点供給の節約は ‖g_C‖‖z − z0‖ 以下（一般の配置）。 -/
theorem two_site_saving_le (x y : ι → F) (s t : ι → V) (p : F) (gx gy : ι → F)
    (hgx : ∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
    (hgy : ∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
    (hsum : ∑ e, (gx e + gy e) = 0) (C : Finset V) (z z0 : F) :
    (∑ e, ‖x e - y e‖)
      - ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
              + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖))
      ≤ ‖∑ e, ((if s e ∈ C then gx e else 0) + (if t e ∈ C then gy e else 0))‖
          * ‖z - z0‖ := by
  set gC := ∑ e, ((if s e ∈ C then gx e else 0) + (if t e ∈ C then gy e else 0)) with hgC
  -- 端点ごとに、自分の側の供給点での線形化で下から押さえる
  have hx : ∀ e, ‖p - x e‖ + ⟪(if s e ∈ C then gx e else 0), z - z0⟫ + ⟪gx e, z0 - p⟫
      ≤ (if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖) := by
    intro e
    split_ifs
    · have := hgx e z
      have hsplit : ⟪gx e, z - z0⟫ + ⟪gx e, z0 - p⟫ = ⟪gx e, z - p⟫ := by
        rw [← inner_add_right]; congr 1; abel
      linarith
    · have := hgx e z0
      simp only [inner_zero_left, add_zero]
      linarith
  have hy : ∀ e, ‖p - y e‖ + ⟪(if t e ∈ C then gy e else 0), z - z0⟫ + ⟪gy e, z0 - p⟫
      ≤ (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖) := by
    intro e
    split_ifs
    · have := hgy e z
      have hsplit : ⟪gy e, z - z0⟫ + ⟪gy e, z0 - p⟫ = ⟪gy e, z - p⟫ := by
        rw [← inner_add_right]; congr 1; abel
      linarith
    · have := hgy e z0
      simp only [inner_zero_left, add_zero]
      linarith
  -- 辺ごとの三角不等式：P0 ≤ B(p)
  have htri : ∀ e, ‖x e - y e‖ ≤ ‖p - x e‖ + ‖p - y e‖ := by
    intro e
    calc ‖x e - y e‖ = ‖(p - y e) - (p - x e)‖ := by congr 1; abel
      _ ≤ ‖p - y e‖ + ‖p - x e‖ := norm_sub_le _ _
      _ = ‖p - x e‖ + ‖p - y e‖ := add_comm _ _
  -- 劣勾配の総和 0 で z0 − p の項が消える
  have hz0 : ∑ e, (⟪gx e, z0 - p⟫ + ⟪gy e, z0 - p⟫) = 0 := by
    simp_rw [← inner_add_left, ← sum_inner, hsum, inner_zero_left]
  have hgCin : ∑ e, (⟪(if s e ∈ C then gx e else 0), z - z0⟫
      + ⟪(if t e ∈ C then gy e else 0), z - z0⟫) = ⟪gC, z - z0⟫ := by
    simp_rw [← inner_add_left, ← sum_inner, hgC]
  have hsumx := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) =>
    add_le_add (hx e) (hy e))
  have hsumt := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => htri e)
  have hcs : -(‖gC‖ * ‖z - z0‖) ≤ ⟪gC, z - z0⟫ := by
    have := abs_real_inner_le_norm gC (z - z0)
    rw [abs_le] at this; linarith
  have hexp : ∑ e, ((‖p - x e‖ + ⟪(if s e ∈ C then gx e else 0), z - z0⟫ + ⟪gx e, z0 - p⟫)
      + (‖p - y e‖ + ⟪(if t e ∈ C then gy e else 0), z - z0⟫ + ⟪gy e, z0 - p⟫))
      = ∑ e, (‖p - x e‖ + ‖p - y e‖) + ⟪gC, z - z0⟫
        + ∑ e, (⟪gx e, z0 - p⟫ + ⟪gy e, z0 - p⟫) := by
    rw [← hgCin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; ext e; ring
  rw [hexp, hz0] at hsumx
  linarith

/-- rank の線の値 ρ（= log R / log q）が ‖g_C‖ 以上なら、二点供給の値段は P0 を下回らない。 -/
theorem two_site_cost_ge (x y : ι → F) (s t : ι → V) (p : F) (gx gy : ι → F)
    (hgx : ∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
    (hgy : ∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
    (hsum : ∑ e, (gx e + gy e) = 0) (C : Finset V) (z z0 : F) (ρ : ℝ)
    (hρ : ‖∑ e, ((if s e ∈ C then gx e else 0) + (if t e ∈ C then gy e else 0))‖ ≤ ρ) :
    ∑ e, ‖x e - y e‖
      ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
              + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ := by
  have h := two_site_saving_le x y s t p gx gy hgx hgy hsum C z z0
  have : ‖∑ e, ((if s e ∈ C then gx e else 0) + (if t e ∈ C then gy e else 0))‖ * ‖z - z0‖
      ≤ ρ * ‖z - z0‖ := mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  linarith


/-! ## 三点以上から供給する方式（2026-12-23 追記）

木 T の各辺 k が定める切断を、供給点の添字の集合 `D k` で与える。根 z0 から点 j までの道の
辺の差ベクトル `d k` を足すと `zs j − z0` になる、という仮定 `hdec` だけを使う
（根つき木なら D k は子の側の部分木、d k = z_子 − z_親）。このとき
  P0 − Σ(各端点から自分の供給点までの長さ) ≤ Σ_k ‖g_{D k}‖ · ‖d k‖
（`multi_site_saving_le`）。二点の場合（D = {C の側}、d = z − z0）が `two_site_saving_le`。 -/

/-- 端点一つ分：供給点 w までの長さを、p での線形化を z0 経由に分けて下から押さえる。 -/
theorem endpoint_lin (p x w z0 g : F) (hg : ∀ z, ‖p - x‖ + ⟪g, z - p⟫ ≤ ‖z - x‖) :
    ‖p - x‖ + ⟪g, w - z0⟫ + ⟪g, z0 - p⟫ ≤ ‖w - x‖ := by
  have := hg w
  have hsplit : ⟪g, w - z0⟫ + ⟪g, z0 - p⟫ = ⟪g, w - p⟫ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

variable {S K : Type*} [Fintype K] [DecidableEq S]

/-- 道の分解を内積に通すと、辺ごとに「その辺の切断の側にいれば g」の内積に分かれる。 -/
theorem inner_decomp (g : F) (D : K → Finset S) (d : K → F) (j : S) :
    ⟪g, ∑ k, (if j ∈ D k then d k else 0)⟫ = ∑ k, ⟪(if j ∈ D k then g else 0), d k⟫ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

omit [DecidableEq V] in
/-- 多点供給の節約は、木の辺ごとの ‖g_{D k}‖‖d k‖ の和以下（一般の配置）。 -/
theorem multi_site_saving_le (x y : ι → F) (s t : ι → V) (p : F) (gx gy : ι → F)
    (hgx : ∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
    (hgy : ∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
    (hsum : ∑ e, (gx e + gy e) = 0)
    (site : V → S) (zs : S → F) (z0 : F) (D : K → Finset S) (d : K → F)
    (hdec : ∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) :
    (∑ e, ‖x e - y e‖) - ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖)
      ≤ ∑ k, ‖∑ e, ((if site (s e) ∈ D k then gx e else 0)
                    + (if site (t e) ∈ D k then gy e else 0))‖ * ‖d k‖ := by
  set G : K → F := fun k => ∑ e, ((if site (s e) ∈ D k then gx e else 0)
                    + (if site (t e) ∈ D k then gy e else 0)) with hG
  have hx : ∀ e, ‖p - x e‖ + ⟪gx e, zs (site (s e)) - z0⟫ + ⟪gx e, z0 - p⟫
      ≤ ‖zs (site (s e)) - x e‖ := fun e => endpoint_lin p (x e) _ z0 (gx e) (hgx e)
  have hy : ∀ e, ‖p - y e‖ + ⟪gy e, zs (site (t e)) - z0⟫ + ⟪gy e, z0 - p⟫
      ≤ ‖zs (site (t e)) - y e‖ := fun e => endpoint_lin p (y e) _ z0 (gy e) (hgy e)
  have htri : ∀ e, ‖x e - y e‖ ≤ ‖p - x e‖ + ‖p - y e‖ := by
    intro e
    calc ‖x e - y e‖ = ‖(p - y e) - (p - x e)‖ := by congr 1; abel
      _ ≤ ‖p - y e‖ + ‖p - x e‖ := norm_sub_le _ _
      _ = ‖p - x e‖ + ‖p - y e‖ := add_comm _ _
  have hz0 : ∑ e, (⟪gx e, z0 - p⟫ + ⟪gy e, z0 - p⟫) = 0 := by
    simp_rw [← inner_add_left, ← sum_inner, hsum, inner_zero_left]
  -- 道に沿った分解で、端点の項を木の辺ごとの項に組み替える
  have hlin : ∑ e, (⟪gx e, zs (site (s e)) - z0⟫ + ⟪gy e, zs (site (t e)) - z0⟫)
      = ∑ k, ⟪G k, d k⟫ := by
    simp_rw [hdec, inner_decomp, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hG, sum_inner, inner_add_left]
  have hcs : ∑ k, -(‖G k‖ * ‖d k‖) ≤ ∑ k, ⟪G k, d k⟫ := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have := abs_real_inner_le_norm (G k) (d k)
    rw [abs_le] at this; linarith
  have hneg : ∑ k, -(‖G k‖ * ‖d k‖) = -∑ k, ‖G k‖ * ‖d k‖ := Finset.sum_neg_distrib _
  have hsumx := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) =>
    add_le_add (hx e) (hy e))
  have hsumt := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => htri e)
  have hexp : ∑ e, ((‖p - x e‖ + ⟪gx e, zs (site (s e)) - z0⟫ + ⟪gx e, z0 - p⟫)
      + (‖p - y e‖ + ⟪gy e, zs (site (t e)) - z0⟫ + ⟪gy e, z0 - p⟫))
      = ∑ e, (‖p - x e‖ + ‖p - y e‖)
        + ∑ e, (⟪gx e, zs (site (s e)) - z0⟫ + ⟪gy e, zs (site (t e)) - z0⟫)
        + ∑ e, (⟪gx e, z0 - p⟫ + ⟪gy e, z0 - p⟫) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; ext e; ring
  rw [hexp, hz0, hlin] at hsumx
  linarith

omit [DecidableEq V] in
/-- 木の辺 k の rank の線の値 ρ k が ‖g_{D k}‖ 以上なら、多点供給の値段は P0 を下回らない。 -/
theorem multi_site_cost_ge (x y : ι → F) (s t : ι → V) (p : F) (gx gy : ι → F)
    (hgx : ∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
    (hgy : ∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
    (hsum : ∑ e, (gx e + gy e) = 0)
    (site : V → S) (zs : S → F) (z0 : F) (D : K → Finset S) (d : K → F)
    (hdec : ∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) (ρ : K → ℝ)
    (hρ : ∀ k, ‖∑ e, ((if site (s e) ∈ D k then gx e else 0)
                    + (if site (t e) ∈ D k then gy e else 0))‖ ≤ ρ k) :
    ∑ e, ‖x e - y e‖
      ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  have h := multi_site_saving_le x y s t p gx gy hgx hgy hsum site zs z0 D d hdec
  have : ∑ k, ‖∑ e, ((if site (s e) ∈ D k then gx e else 0)
                    + (if site (t e) ∈ D k then gy e else 0))‖ * ‖d k‖
      ≤ ∑ k, ρ k * ‖d k‖ :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hρ k) (norm_nonneg _))
  linarith

/-! ## 総和 0 の劣勾配の存在（仮定 `hsum` を外す、2026-12-23 追記）

p が端点までの距離の和の最小点なら、p に重ならない端点の単位ベクトルの和 U は
‖U‖ ≤ n0（重なる端点の数）を満たす（−U 方向へ動かしたときの増え方を比べる）。
重なる端点に −U/n0 を配れば総和 0 の劣勾配になる（`exists_zero_sum_subgrad`）。 -/

/-- 平方根の接線の評価：a ≠ 0 なら ‖a − tU‖ ≤ ‖a‖ − t⟪a/‖a‖, U⟫ + t²‖U‖²/(2‖a‖)。 -/
theorem norm_sub_smul_le (a U : F) (ha : a ≠ 0) (t : ℝ) :
    ‖a - t • U‖ ≤ ‖a‖ - t * ⟪‖a‖⁻¹ • a, U⟫ + t ^ 2 * ‖U‖ ^ 2 / (2 * ‖a‖) := by
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hN2 : ‖a - t • U‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * ⟪a, U⟫ + t ^ 2 * ‖U‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hN := norm_nonneg (a - t • U)
  have key : 2 * ‖a‖ * ‖a - t • U‖ ≤ 2 * ‖a‖ ^ 2 - 2 * t * ⟪a, U⟫ + t ^ 2 * ‖U‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖a - t • U‖)]
  have heq : 2 * ‖a‖ * (‖a‖ - t * ⟪‖a‖⁻¹ • a, U⟫ + t ^ 2 * ‖U‖ ^ 2 / (2 * ‖a‖))
      = 2 * ‖a‖ ^ 2 - 2 * t * ⟪a, U⟫ + t ^ 2 * ‖U‖ ^ 2 := by
    rw [real_inner_smul_left]
    field_simp
  exact le_of_mul_le_mul_left (by rw [heq]; exact key) (by positivity)

/-- 最小点 p では、総和 0 の劣勾配の族がとれる。 -/
theorem exists_zero_sum_subgrad {J : Type*} [Fintype J] (τ : J → F) (p : F)
    (hmin : ∀ z, ∑ j, ‖p - τ j‖ ≤ ∑ j, ‖z - τ j‖) :
    ∃ g : J → F, (∀ j z, ‖p - τ j‖ + ⟪g j, z - p⟫ ≤ ‖z - τ j‖) ∧ ∑ j, g j = 0 := by
  classical
  set u : J → F := fun j => if τ j = p then 0 else ‖p - τ j‖⁻¹ • (p - τ j) with hu
  set U : F := ∑ j, u j with hUdef
  set n0 : ℕ := (Finset.univ.filter (fun j => τ j = p)).card with hn0
  set c : J → ℝ := fun j => if τ j = p then 0 else ‖U‖ ^ 2 / (2 * ‖p - τ j‖) with hc
  -- −U 方向へ t だけ動かしたときの、端点ごとの増え方
  have hpt : ∀ t, 0 < t → ∀ j, ‖(p - t • U) - τ j‖
      ≤ ‖p - τ j‖ + (if τ j = p then t * ‖U‖ else 0) - t * ⟪u j, U⟫ + t ^ 2 * c j := by
    intro t ht j
    by_cases h : τ j = p
    · simp only [hu, hc, h, if_true, sub_self, norm_zero, inner_zero_left, mul_zero,
        zero_add, sub_zero, add_zero]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    · simp only [hu, hc, h, if_false, add_zero]
      have hne : p - τ j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hrw : (p - t • U) - τ j = (p - τ j) - t • U := by abel
      rw [hrw]
      have := norm_sub_smul_le (p - τ j) U hne t
      rw [mul_div_assoc] at this
      linarith
  have hcnt : ∀ t : ℝ, ∑ j, (if τ j = p then t * ‖U‖ else 0) = n0 * (t * ‖U‖) := by
    intro t
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have huU : ∑ j, ⟪u j, U⟫ = ‖U‖ ^ 2 := by
    rw [← sum_inner, ← hUdef, real_inner_self_eq_norm_sq]
  have hstep : ∀ t, 0 < t → ‖U‖ ^ 2 ≤ n0 * ‖U‖ + t * ∑ j, c j := by
    intro t ht
    have h1 := hmin (p - t • U)
    have h2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpt t ht j)
    have hexp : ∑ j, (‖p - τ j‖ + (if τ j = p then t * ‖U‖ else 0) - t * ⟪u j, U⟫
        + t ^ 2 * c j)
        = ∑ j, ‖p - τ j‖ + ∑ j, (if τ j = p then t * ‖U‖ else 0) - t * ∑ j, ⟪u j, U⟫
          + t ^ 2 * ∑ j, c j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    rw [hexp, hcnt, huU] at h2
    have h3 : t * ‖U‖ ^ 2 ≤ t * (n0 * ‖U‖ + t * ∑ j, c j) := by nlinarith
    exact le_of_mul_le_mul_left h3 ht
  have hsq : ‖U‖ ^ 2 ≤ n0 * ‖U‖ := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hcnn : 0 ≤ ∑ j, c j := Finset.sum_nonneg (fun j _ => by
      simp only [hc]; split_ifs
      · exact le_refl 0
      · positivity)
    have ht : 0 < ε / (∑ j, c j + 1) := by positivity
    have := hstep _ ht
    have hle : ε / (∑ j, c j + 1) * ∑ j, c j ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hUle : ‖U‖ ≤ n0 := by
    rcases (norm_nonneg U).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  refine ⟨fun j => if τ j = p then -((n0 : ℝ)⁻¹ • U) else u j, ?_, ?_⟩
  · intro j z
    by_cases h : τ j = p
    · simp only [h, if_true]
      apply ball_subgrad
      rw [norm_neg, norm_smul, norm_inv, Real.norm_natCast]
      rcases Nat.eq_zero_or_pos n0 with hz | hpos
      · rw [hz]; simp
      · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos), mul_one]; exact hUle
    · simp only [h, if_false, hu]
      exact unit_subgrad p (τ j) z (Ne.symm h)
  · have hsplit : ∑ j, (if τ j = p then -((n0 : ℝ)⁻¹ • U) else u j)
        = ∑ j, (if τ j = p then -((n0 : ℝ)⁻¹ • U) else 0) + U := by
      rw [hUdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : τ j = p
      · simp [hu, h]
      · simp [h]
    rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← hn0]
    rcases Nat.eq_zero_or_pos n0 with hz | hpos
    · have : U = 0 := by
        have : ‖U‖ ≤ 0 := by rw [hz] at hUle; exact_mod_cast hUle
        exact norm_le_zero_iff.mp this
      rw [hz, this]; simp
    · rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_smul, neg_add_cancel]

/-- 二点・多点の定理の仮定（劣勾配と総和 0）は、p が最小点であることから出る。 -/
theorem exists_edge_subgrad (x y : ι → F) (p : F)
    (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖)) :
    ∃ gx gy : ι → F, (∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
      ∧ (∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
      ∧ ∑ e, (gx e + gy e) = 0 := by
  have hmin' : ∀ z, ∑ j : ι ⊕ ι, ‖p - Sum.elim x y j‖ ≤ ∑ j : ι ⊕ ι, ‖z - Sum.elim x y j‖ := by
    intro z
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    exact hmin z
  obtain ⟨g, hg, hs⟩ := exists_zero_sum_subgrad (Sum.elim x y) p hmin'
  refine ⟨fun e => g (Sum.inl e), fun e => g (Sum.inr e), fun e z => hg (Sum.inl e) z,
    fun e z => hg (Sum.inr e) z, ?_⟩
  rw [Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type] at hs
  exact hs


universe u

/-! ## 低次元での否定を、量化の順をはっきりさせて定理にする（2026-12-23 追記）

量化の順（cuts.tex の論法に合わせる）：端点の配置（と最小点 p）が先に決まる。
その後で、項の切断（木の切断）が来る。供給点 z_j・z0 はさらに後で、どう選んでもよい。
結論は「∀ 配置、∃ 頂点の並べ方（鎖 C 0 ⊆ C 1 ⊆ …）、∀ 区間で作る木、∀ 供給点、
ρ_k ≥ 2cΔ なら値段は P0 を下回らない」（`lowdim_multi_site_cost_ge`）。二点で
|C| = j の切断を指定する版が `lowdim_two_site_cost_ge`。

ℝ^k の Steinitz の補題（Grinberg–Sevastyanov 1980：総和 0、長さ ≤ Δ のベクトルは、
途中和がすべて kΔ 以下になる順に並べられる）は、この節では性質 `SteinitzChain F c` として
受け取る。有限次元で c = finrank とできることは末尾の (viii) で証明（`steinitzChain_finrank`）、
1 次元の c = 1 は `steinitzChain_real`。 -/

/-- Steinitz の性質（鎖の形）：総和 0、長さ ≤ Δ の有限個のベクトルに、大きさ min m N の
入れ子の部分集合 C m（= 並べ方の最初の m 個）があり、どの C m の和も長さ c·Δ 以下。
有限次元（任意のノルム）で c = finrank とできるのが Grinberg–Sevastyanov 1980（`steinitzChain_finrank`）。 -/
def SteinitzChain.{w, v} (E : Type v) [SeminormedAddCommGroup E] (c : ℝ) : Prop :=
  ∀ (W : Type w) [Fintype W] (a : W → E) (Δ : ℝ), 0 ≤ Δ → (∀ w, ‖a w‖ ≤ Δ) → ∑ w, a w = 0 →
    ∃ C : ℕ → Finset W, Monotone C ∧ (∀ m, (C m).card = min m (Fintype.card W))
      ∧ ∀ m, ‖∑ w ∈ C m, a w‖ ≤ c * Δ

/-- 区間の和は二つの途中和の差：途中和がすべて M 以下なら、どの区間の和も 2M 以下（数列版）。 -/
theorem Ico_sum_norm_le {E : Type*} [SeminormedAddCommGroup E] (a : ℕ → E) (M : ℝ)
    (h : ∀ n, ‖∑ i ∈ Finset.range n, a i‖ ≤ M) (m n : ℕ) (hmn : m ≤ n) :
    ‖∑ i ∈ Finset.Ico m n, a i‖ ≤ 2 * M := by
  rw [Finset.sum_Ico_eq_sub _ hmn]
  have := norm_sub_le (∑ i ∈ Finset.range n, a i) (∑ i ∈ Finset.range m, a i)
  linarith [h n, h m]

/-- 鎖の版：C が入れ子で、どの C m の和も M 以下なら、区間 C n \ C m の和は 2M 以下。 -/
theorem chain_interval_norm_le {E W : Type*} [SeminormedAddCommGroup E] [DecidableEq W]
    (a : W → E) (C : ℕ → Finset W) (hC : Monotone C) (M : ℝ)
    (h : ∀ m, ‖∑ w ∈ C m, a w‖ ≤ M) (m n : ℕ) (hmn : m ≤ n) :
    ‖∑ w ∈ C n \ C m, a w‖ ≤ 2 * M := by
  have hs := Finset.sum_sdiff (hC hmn) (f := a)
  have : ∑ w ∈ C n \ C m, a w = ∑ w ∈ C n, a w - ∑ w ∈ C m, a w := by rw [← hs]; abel
  rw [this]
  have := norm_sub_le (∑ w ∈ C n, a w) (∑ w ∈ C m, a w)
  linarith [h n, h m]

/-- 1 次元の Steinitz（c = 1）：符号が逆の要素を一つずつ足していく。`exists_small_subset` と
同じ論法を、入れ子の鎖が出る形にしたもの。 -/
theorem steinitzChain_real : SteinitzChain.{u} ℝ 1 := by
  intro W _ a Δ hΔ ha hsum
  classical
  have hstep : ∀ C : Finset W, |∑ w ∈ C, a w| ≤ Δ → C ≠ Finset.univ →
      ∃ y ∉ C, |∑ w ∈ C, a w + a y| ≤ Δ := by
    intro C hCb hne
    have hout : ∑ w ∈ Finset.univ \ C, a w = -∑ w ∈ C, a w := by
      have := Finset.sum_sdiff (Finset.subset_univ C) (f := a)
      rw [hsum] at this; linarith
    have hne' : (Finset.univ \ C).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro h; exact hne (Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x)))
    have haD : ∀ y, |a y| ≤ Δ := fun y => by simpa [Real.norm_eq_abs] using ha y
    rcases le_or_gt (∑ w ∈ C, a w) 0 with h | h
    · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Finset.univ \ C, 0 ≤ a y := by
        by_contra hc
        push Not at hc
        have : ∑ w ∈ Finset.univ \ C, a w < 0 := Finset.sum_neg (fun x hx => hc x hx) hne'
        linarith
      refine ⟨y, (Finset.mem_sdiff.mp hy).2, ?_⟩
      have hyD := haD y
      rw [abs_le] at hCb hyD ⊢
      constructor <;> linarith
    · obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Finset.univ \ C, a y < 0 := by
        by_contra hc
        push Not at hc
        have : 0 ≤ ∑ w ∈ Finset.univ \ C, a w := Finset.sum_nonneg (fun x hx => hc x hx)
        linarith
      refine ⟨y, (Finset.mem_sdiff.mp hy).2, ?_⟩
      have hyD := haD y
      rw [abs_le] at hCb hyD ⊢
      constructor <;> linarith
  choose f hf1 hf2 using hstep
  let P := {C : Finset W // |∑ w ∈ C, a w| ≤ Δ}
  let step : P → P := fun C =>
    if h : C.1 = Finset.univ then C
    else ⟨insert (f C.1 C.2 h) C.1, by
      rw [Finset.sum_insert (hf1 C.1 C.2 h), add_comm]; exact hf2 C.1 C.2 h⟩
  let start : P := ⟨∅, by simpa using hΔ⟩
  have hsub : ∀ C : P, C.1 ⊆ (step C).1 := by
    intro C
    by_cases h : C.1 = Finset.univ
    · simp [step, h]
    · simp only [step, h, dif_neg, not_false_eq_true]
      exact Finset.subset_insert _ _
  have hcard : ∀ m, (step^[m] start).1.card = min m (Fintype.card W) := by
    intro m
    induction m with
    | zero => simp [start]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : (step^[m] start).1 = Finset.univ
      · have hN : (step^[m] start).1.card = Fintype.card W := by rw [h]; exact Finset.card_univ
        simp only [step, h, dif_pos]
        rw [Finset.card_univ]
        rw [ih] at hN; omega
      · simp only [step, h, dif_neg, not_false_eq_true]
        rw [Finset.card_insert_of_notMem (hf1 _ _ h), ih]
        have hlt : (step^[m] start).1.card < Fintype.card W := by
          rcases (Finset.card_le_univ (step^[m] start).1).lt_or_eq with hl | he
          · exact hl
          · exact absurd ((Finset.card_eq_iff_eq_univ _).mp he) h
        rw [ih] at hlt; omega
  refine ⟨fun m => (step^[m] start).1, ?_, hcard, ?_⟩
  · refine monotone_nat_of_le_succ (fun m => ?_)
    show (step^[m] start).1 ⊆ (step^[m+1] start).1
    rw [Function.iterate_succ_apply']
    exact hsub _
  · intro m
    rw [one_mul, Real.norm_eq_abs]
    exact (step^[m] start).2

/-- 劣勾配の長さは 1 以下。 -/
theorem subgrad_norm_le_one (p x g : F) (hg : ∀ z, ‖p - x‖ + ⟪g, z - p⟫ ≤ ‖z - x‖) :
    ‖g‖ ≤ 1 := by
  have h := hg (p + g)
  have htri : ‖(p + g) - x‖ ≤ ‖g‖ + ‖p - x‖ := by
    calc ‖(p + g) - x‖ = ‖g + (p - x)‖ := by congr 1; abel
      _ ≤ ‖g‖ + ‖p - x‖ := norm_add_le _ _
  have hin : ⟪g, (p + g) - p⟫ = ‖g‖ ^ 2 := by
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq]
  rw [hin] at h
  nlinarith [norm_nonneg g]

omit [InnerProductSpace ℝ F] in
/-- 端点ごとの和を頂点ごとに束ね直す：切断 A の側の端点の劣勾配の和 = Σ_{v∈A} a_v。 -/
theorem endpoint_sum_regroup (s t : ι → V) (gx gy : ι → F) (A : Finset V) :
    ∑ e, ((if s e ∈ A then gx e else 0) + (if t e ∈ A then gy e else 0))
      = ∑ v ∈ A, ∑ e, ((if s e = v then gx e else 0) + (if t e = v then gy e else 0)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- 最小点 p をもつ配置では、総和 0 の劣勾配と、どの途中の切断でも ‖g_C‖ ≤ cΔ となる
頂点の鎖がとれる（次数 ≤ Δ、Steinitz の性質を仮定）。 -/
theorem exists_balanced_chain {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (p : F) (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖)) :
    ∃ gx gy : ι → F, (∀ e z, ‖p - x e‖ + ⟪gx e, z - p⟫ ≤ ‖z - x e‖)
      ∧ (∀ e z, ‖p - y e‖ + ⟪gy e, z - p⟫ ≤ ‖z - y e‖)
      ∧ ∑ e, (gx e + gy e) = 0
      ∧ ∃ C : ℕ → Finset V, Monotone C ∧ (∀ m, (C m).card = min m (Fintype.card V))
        ∧ ∀ m, ‖∑ e, ((if s e ∈ C m then gx e else 0) + (if t e ∈ C m then gy e else 0))‖
            ≤ c * Δ := by
  obtain ⟨gx, gy, hgx, hgy, hsum⟩ := exists_edge_subgrad x y p hmin
  set a : V → F := fun v => ∑ e, ((if s e = v then gx e else 0) + (if t e = v then gy e else 0))
    with ha
  have hnorm : ∀ v, ‖a v‖ ≤ Δ := by
    intro v
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (hdeg v))
    have hb : ∀ e, ‖(if s e = v then gx e else 0) + (if t e = v then gy e else 0)‖
        ≤ (if s e = v then (1 : ℝ) else 0) + (if t e = v then 1 else 0) := by
      intro e
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · split_ifs
        · exact subgrad_norm_le_one p (x e) (gx e) (hgx e)
        · simp
      · split_ifs
        · exact subgrad_norm_le_one p (y e) (gy e) (hgy e)
        · simp
    refine le_trans (Finset.sum_le_sum (fun e _ => hb e)) (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    push_cast; ring
  have hasum : ∑ v, a v = 0 := by
    have := endpoint_sum_regroup s t gx gy Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    rw [ha, ← this, hsum]
  obtain ⟨C, hmono, hcard, hC⟩ := hSt V a Δ hΔ hnorm hasum
  refine ⟨gx, gy, hgx, hgy, hsum, C, hmono, hcard, fun m => ?_⟩
  rw [endpoint_sum_regroup]
  exact hC m

/-- 低次元での否定（二点、大きさ j を指定）：最小点 p をもつどの配置でも、どの j ≤ |V| にも
大きさ j の切断 C があって、ρ ≥ cΔ なら、どの供給点 z, z0 でもこの切断の二点供給は P0 を下回らない。 -/
theorem lowdim_two_site_cost_ge {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (p : F) (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖)) :
    ∀ j ≤ Fintype.card V, ∃ C : Finset V, C.card = j ∧ ∀ (z z0 : F) (ρ : ℝ), c * Δ ≤ ρ →
      ∑ e, ‖x e - y e‖
        ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ := by
  obtain ⟨gx, gy, hgx, hgy, hsum, Cc, -, hcard, hb⟩ :=
    exists_balanced_chain hSt x y s t hΔ hdeg p hmin
  intro j hj
  refine ⟨Cc j, by rw [hcard]; omega, fun z z0 ρ hρ => ?_⟩
  exact two_site_cost_ge x y s t p gx gy hgx hgy hsum (Cc j) z z0 ρ (le_trans (hb j) hρ)

/-- 低次元での否定（木で多点供給）：最小点 p をもつどの配置でも、頂点の並べ方（鎖）が一つあって、
各辺の切断がその区間になっているどの木、どの供給点についても、ρ_k ≥ 2cΔ なら多点供給は
P0 を下回らない。並べ方は配置だけで決まり、木と供給点はその後に何を選んでもよい。 -/
theorem lowdim_multi_site_cost_ge {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (p : F) (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖)) :
    ∃ Cc : ℕ → Finset V, Monotone Cc ∧ (∀ m, (Cc m).card = min m (Fintype.card V)) ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ m n, m ≤ n ∧ ∀ v, site v ∈ D k ↔ v ∈ Cc n \ Cc m) →
        ∀ ρ : K → ℝ, (∀ k, 2 * (c * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨gx, gy, hgx, hgy, hsum, Cc, hmono, hcard, hb⟩ :=
    exists_balanced_chain hSt x y s t hΔ hdeg p hmin
  refine ⟨Cc, hmono, hcard, ?_⟩
  intro S K _ _ site zs z0 D d hdec hint ρ hρ
  refine multi_site_cost_ge x y s t p gx gy hgx hgy hsum site zs z0 D d hdec ρ (fun k => ?_)
  obtain ⟨m, n, hmn, hiff⟩ := hint k
  have hrw : ∑ e, ((if site (s e) ∈ D k then gx e else 0)
      + (if site (t e) ∈ D k then gy e else 0))
      = ∑ e, ((if s e ∈ Cc n \ Cc m then gx e else 0)
      + (if t e ∈ Cc n \ Cc m then gy e else 0)) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [hiff]
  rw [hrw, endpoint_sum_regroup]
  refine le_trans ?_ (hρ k)
  apply chain_interval_norm_le _ Cc hmono (c * Δ) _ m n hmn
  intro m'
  rw [← endpoint_sum_regroup]
  exact hb m'

/-! ## 最小点の存在（2026-12-23 追記）

有限次元では、端点までの距離の和 B(z) = Σ_j ‖z − τ_j‖ に最小点がある（連続で、
cocompact に沿って atTop へ行くので）。J が空なら B = 0 で、どの点も最小点。 -/

theorem exists_min_sum_dist [FiniteDimensional ℝ F] {J : Type*} [Fintype J] (τ : J → F) :
    ∃ p : F, ∀ z, ∑ j, ‖p - τ j‖ ≤ ∑ j, ‖z - τ j‖ := by
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j0⟩⟩
  · exact ⟨0, fun z => by simp⟩
  · have hc : Continuous (fun z : F => ∑ j, ‖z - τ j‖) := by fun_prop
    have ht : Filter.Tendsto (fun z : F => ∑ j, ‖z - τ j‖) (Filter.cocompact F) Filter.atTop := by
      have h1 : Filter.Tendsto (fun z : F => ‖z‖ - ‖τ j0‖) (Filter.cocompact F) Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
      refine Filter.tendsto_atTop_mono (fun z => ?_) h1
      have hsingle : ‖z - τ j0‖ ≤ ∑ j, ‖z - τ j‖ :=
        Finset.single_le_sum (f := fun j => ‖z - τ j‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ j0)
      have := norm_sub_norm_le z (τ j0)
      linarith
    exact hc.exists_forall_le ht

/-- 1 次元の、仮定なしの版：直線上のどの配置にも頂点の並べ方があって、区間で作るどの木、
どの供給点でも、ρ_k ≥ 2Δ なら多点供給は P0 を下回らない（最小点・Steinitz ともに証明済み）。 -/
theorem line_multi_site_cost_ge {Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (x y : ι → ℝ) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ) :
    ∃ Cc : ℕ → Finset V, Monotone Cc ∧ (∀ m, (Cc m).card = min m (Fintype.card V)) ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → ℝ) (z0 : ℝ)
        (D : K → Finset S) (d : K → ℝ),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ m n, m ≤ n ∧ ∀ v, site v ∈ D k ↔ v ∈ Cc n \ Cc m) →
        ∀ ρ : K → ℝ, (∀ k, 2 * Δ ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨p, hp⟩ := exists_min_sum_dist (Sum.elim x y)
  have hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖) := by
    intro z
    have := hp z
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      using this
  obtain ⟨Cc, h1, h2, h3⟩ := lowdim_multi_site_cost_ge steinitzChain_real x y s t hΔ hdeg p hmin
  refine ⟨Cc, h1, h2, ?_⟩
  intro S K _ _ site zs z0 D d hdec hint ρ hρ
  exact h3 site zs z0 D d hdec hint ρ (fun k => by rw [one_mul]; exact hρ k)


/-! ## 帰りがけ順で部分木が区間になる・強い読みの族（2026-12-23 (vii) 追記）

根つき順序木 `LTree`（節点にラベル、子に並び順）の帰りがけ順 `postorder` では、どの部分木の
帰りがけ順も全体の帰りがけ順の連続した区間（infix）になる（`postorder_infix`）。重複のない
並びの区間は、先頭 n 個から先頭 m 個を除いた集合である（`infix_eq_take_sdiff`）。Steinitz の
鎖は重複のない並びとして書ける（`exists_list_of_chain`）。この三つで、木の切断が鎖の区間で
あるという `lowdim_multi_site_cost_ge` の仮定を、「木の形 τ（位置 0..N−1 で帰りがけ順に番号づけ）
を並べ方 σ で頂点に貼る」という組み立てに置き換えた（`lowdim_tree_cost_ge`）。

強い読み（分解の側が先に族を出し、下界側はそれを見て配置を選ぶ）での族の数：木の形を一つ固定し、
貼り方 σ を全部並べると族は N! 個（`tree_family_card`）。どの配置にも、その配置の Steinitz の
並べ方に当たる σ が族の中にある。二点（辺一本の木）では大きさ j の切断全体で C(N, j) ≤ 2^N 個
（`two_site_family_card_le`、`strong_two_site_family`）。 -/

/-- 根つき順序木：各節点にラベル、子は並び順つき。 -/
inductive LTree (α : Type*) where
  | node : α → List (LTree α) → LTree α

namespace LTree

variable {α : Type*}

/-- 帰りがけ順：子の部分木を左から順に、最後に根。 -/
def postorder : LTree α → List α
  | node a cs => (cs.map postorder).flatten ++ [a]

/-- s は t の部分木（t 自身、または子の部分木の部分木）。 -/
inductive IsSub : LTree α → LTree α → Prop
  | refl (t : LTree α) : IsSub t t
  | child {s c : LTree α} {a : α} {cs : List (LTree α)} : IsSub s c → c ∈ cs → IsSub s (node a cs)

/-- 部分木の帰りがけ順は、全体の帰りがけ順の連続した区間。 -/
theorem postorder_infix {s t : LTree α} (h : IsSub s t) : s.postorder <:+: t.postorder := by
  induction h with
  | refl => exact List.infix_refl _
  | @child c a cs _ hc ih =>
    refine ih.trans ?_
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hc
    rw [postorder]
    refine ⟨(l1.map postorder).flatten, (l2.map postorder).flatten ++ [a], ?_⟩
    simp [List.append_assoc]

/-! ### 付け直し：どの形の木も帰りがけ順で 0..N−1 に番号づけできる

頂点の型 α の任意の木 t で帰りがけ順に重複がなく長さ N なら、ラベル替え f : α → Fin N で
τ := t.map f が `τ.postorder = finRange N` を満たし（`exists_relabel_finRange`）、t の部分木 s は
τ の部分木 s.map f に移る（`IsSub.map`）。部分木の頂点集合は σ で貼ると g := σ ∘ f で貼ったものと
一致する（`mem_postorder_map_relabel`）。

原典にない限定：帰りがけ順に重複がない（節点一つにラベル一つ）という仮定 `t.postorder.Nodup` を
置く。f は「帰りがけ順の何番目か」（`List.idxOf`）で、帰りがけ順に現れないラベルには 0 を返す
（その値は結論に効かない）。付け直しは t → τ の一方向だけを示し、τ の部分木がすべて t の部分木の
像であること（逆向き）は示していない（任意の形への拡張には一方向で足りる）。 -/

variable {β : Type*}

/-- ラベルの付け替え（木の形はそのまま）。 -/
def map (f : α → β) : LTree α → LTree β
  | node a cs => node (f a) (cs.map (map f))

/-- 付け替えた木の帰りがけ順は、帰りがけ順の付け替え。 -/
theorem postorder_map (f : α → β) : ∀ t : LTree α, (t.map f).postorder = t.postorder.map f
  | node a cs => by
    rw [map, postorder, postorder, List.map_append, List.map_flatten, List.map_map,
      List.map_map]
    congr 2
    exact List.map_congr_left fun c _ => postorder_map f c

/-- 部分木は付け替えで部分木に移る。 -/
theorem IsSub.map (f : α → β) {s t : LTree α} (h : IsSub s t) : IsSub (s.map f) (t.map f) := by
  induction h with
  | refl => exact IsSub.refl _
  | @child c a cs _ hc ih =>
    rw [LTree.map]
    exact IsSub.child ih (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- 帰りがけ順は空でない。 -/
theorem postorder_ne_nil : ∀ t : LTree α, t.postorder ≠ []
  | node a cs => by simp [postorder]

/-- 付け直しの主定理：帰りがけ順に重複がなく長さ N の木 t には、ラベル替え f : α → Fin N が
あって、τ := t.map f の帰りがけ順は finRange N。部分木は `IsSub.map` で τ の部分木に移る。 -/
theorem exists_relabel_finRange [DecidableEq α] {N : ℕ} (t : LTree α)
    (hnd : t.postorder.Nodup) (hlen : t.postorder.length = N) :
    ∃ f : α → Fin N, (t.map f).postorder = List.finRange N := by
  set L := t.postorder with hL
  have hpos : 0 < N := by
    rw [← hlen]; exact List.length_pos_iff.mpr (postorder_ne_nil t)
  let f : α → Fin N := fun a => if h : L.idxOf a < N then ⟨_, h⟩ else ⟨0, hpos⟩
  refine ⟨f, ?_⟩
  rw [postorder_map, ← hL]
  apply List.ext_getElem (by simp [hlen])
  intro n h1 h2
  have hn : n < L.length := by simpa using h1
  have hidx : L.idxOf L[n] = n := List.Nodup.idxOf_getElem hnd n hn
  simp only [List.getElem_map, List.getElem_finRange, f]
  rw [dif_pos (by rw [hidx]; omega)]
  ext
  simp [hidx]

/-- 部分木の頂点集合の対応：σ で貼った τ の部分木 s.map f の頂点集合は、g := σ ∘ f で
s のラベルを貼った集合と一致する。 -/
theorem mem_postorder_map_relabel {N : ℕ} {V : Type*} (f : α → Fin N) (σ : Fin N ≃ V)
    (s : LTree α) (v : V) :
    σ.symm v ∈ (s.map f).postorder ↔ v ∈ s.postorder.map (σ ∘ f) := by
  rw [postorder_map, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩; exact ⟨a, ha, by simp [he]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by simp⟩

/-- 付け直しのまとめ（系で使う形）：帰りがけ順に重複がなく長さ N の木 t には、ラベル替え f で
τ := t.map f が `τ.postorder = finRange N` を満たし、どの貼り方 σ についても、t の部分木 s で
「v ∈ s.postorder.map (σ ∘ f)」と書ける頂点集合は、τ の部分木 u で「σ.symm v ∈ u.postorder」と
書ける。 -/
theorem relabel_sub_transfer [DecidableEq α] {N : ℕ} (t : LTree α)
    (hnd : t.postorder.Nodup) (hlen : t.postorder.length = N) :
    ∃ f : α → Fin N, (t.map f).postorder = List.finRange N ∧
      ∀ {V : Type*} (σ : Fin N ≃ V) (P : V → Prop),
        (∃ s, IsSub s t ∧ ∀ v, P v ↔ v ∈ s.postorder.map (σ ∘ f)) →
        ∃ u, IsSub u (t.map f) ∧ ∀ v, P v ↔ σ.symm v ∈ u.postorder := by
  obtain ⟨f, hf⟩ := exists_relabel_finRange t hnd hlen
  refine ⟨f, hf, fun σ P ⟨s, hs, hP⟩ => ⟨s.map f, hs.map f, fun v => ?_⟩⟩
  rw [hP v, mem_postorder_map_relabel]

/-- 付け直し f と貼り方 σ の合成 σ ∘ f は、帰りがけ順のラベルの集合から V 全体への全単射。 -/
theorem relabel_bijOn {N : ℕ} {V : Type*} (t : LTree α)
    (f : α → Fin N) (hf : (t.map f).postorder = List.finRange N) (σ : Fin N ≃ V) :
    Set.BijOn (σ ∘ f) {a | a ∈ t.postorder} Set.univ := by
  rw [postorder_map] at hf
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro a ha b hb hab
    have hnd' : (t.postorder.map f).Nodup := by rw [hf]; exact List.nodup_finRange N
    exact List.inj_on_of_nodup_map hnd' ha hb (σ.injective hab)
  · intro v _
    have hmem : σ.symm v ∈ t.postorder.map f := by rw [hf]; exact List.mem_finRange _
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hmem
    exact ⟨a, ha, by simp [he]⟩

end LTree

/-- 重複のない並び L の区間 B は、先頭 n 個の集合から先頭 m 個の集合を除いたもの。 -/
theorem infix_eq_take_sdiff {W : Type*} [DecidableEq W] {B L : List W} (hL : L.Nodup)
    (h : B <:+: L) :
    ∃ m n, m ≤ n ∧ ∀ v, v ∈ B ↔ v ∈ (L.take n).toFinset \ (L.take m).toFinset := by
  obtain ⟨A, C, rfl⟩ := h
  refine ⟨A.length, A.length + B.length, by omega, fun v => ?_⟩
  have h1 : (A ++ B ++ C).take (A.length + B.length) = A ++ B :=
    List.take_left' (by simp)
  have h2 : (A ++ B ++ C).take A.length = A := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have hdis := List.disjoint_of_nodup_append (hL.sublist (List.sublist_append_left (A ++ B) C))
  rw [h1, h2, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, List.mem_append]
  constructor
  · intro hv; exact ⟨Or.inr hv, fun hA => hdis hA hv⟩
  · rintro ⟨hv | hv, hA⟩
    · exact absurd hv hA
    · exact hv

/-- 入れ子の鎖（大きさ min m N）は、重複のない並び L の先頭 m 個の集合として書ける。 -/
theorem exists_list_of_chain {W : Type*} [Fintype W] [DecidableEq W] (C : ℕ → Finset W)
    (hC : Monotone C) (hcard : ∀ m, (C m).card = min m (Fintype.card W)) :
    ∃ L : List W, L.Nodup ∧ L.length = Fintype.card W ∧ ∀ m, (L.take m).toFinset = C m := by
  have key : ∀ m ≤ Fintype.card W, ∃ L : List W, L.Nodup ∧ L.length = m ∧
      ∀ i ≤ m, (L.take i).toFinset = C i := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], List.nodup_nil, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : C 0 = ∅ := Finset.card_eq_zero.mp (by rw [hcard]; simp)
      rw [h0]; rfl
    | succ m ih =>
      intro hm
      obtain ⟨L, hnd, hlen, hL⟩ := ih (by omega)
      have hsub : C m ⊆ C (m + 1) := hC (Nat.le_succ m)
      have hlt : (C m).card < (C (m + 1)).card := by rw [hcard, hcard]; omega
      obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hLm : L.toFinset = C m := by
        have := hL m le_rfl; rwa [List.take_of_length_le (by omega)] at this
      have hxL : x ∉ L := by
        intro h; exact hx2 (hLm ▸ List.mem_toFinset.mpr h)
      refine ⟨L ++ [x], ?_, by simp [hlen], fun i hi => ?_⟩
      · rw [← List.concat_eq_append]; exact hnd.concat hxL
      · rcases Nat.lt_or_ge i (m + 1) with h | h
        · rw [List.take_append_of_le_length (by omega)]; exact hL i (by omega)
        · have hi : i = m + 1 := by omega
          subst hi
          rw [List.take_of_length_le (by simp [hlen])]
          have hins : (L ++ [x]).toFinset = insert x (C m) := by
            rw [← hLm]; ext v; simp
          rw [hins]
          refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hx1 hsub) ?_
          rw [Finset.card_insert_of_notMem hx2, hcard, hcard]; omega
  obtain ⟨L, hnd, hlen, hL⟩ := key _ le_rfl
  refine ⟨L, hnd, hlen, fun m => ?_⟩
  rcases le_or_gt m (Fintype.card W) with h | h
  · exact hL m h
  · rw [List.take_of_length_le (by omega)]
    have h1 := hL _ le_rfl
    rw [List.take_of_length_le (by omega)] at h1
    rw [h1, Finset.eq_univ_of_card (C (Fintype.card W)) (by rw [hcard]; simp),
      Finset.eq_univ_of_card (C m) (by rw [hcard]; omega)]

/-- 低次元での否定（木の形を固定、課題 B の組み立て込み）：最小点 p をもつどの配置にも、
位置 0..N−1 から頂点への貼り方 σ が一つあって、木の形 τ（帰りがけ順の番号づけ）の各部分木を
σ で貼った頂点集合を辺の切断とする多点供給は、ρ_k ≥ 2cΔ ならどの供給点でも P0 を下回らない。 -/
theorem lowdim_tree_cost_ge {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (p : F) (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖))
    (τ : LTree (Fin (Fintype.card V))) (hτ : τ.postorder = List.finRange (Fintype.card V)) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ u, LTree.IsSub u τ ∧ ∀ v, site v ∈ D k ↔ σ.symm v ∈ u.postorder) →
        ∀ ρ : K → ℝ, (∀ k, 2 * (c * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨Cc, hmono, hcard, hmain⟩ := lowdim_multi_site_cost_ge hSt x y s t hΔ hdeg p hmin
  obtain ⟨L, hnd, hlen, hL⟩ := exists_list_of_chain Cc hmono hcard
  have hall : ∀ v, v ∈ L := by
    intro v
    have h := hL (Fintype.card V)
    rw [List.take_of_length_le (by omega)] at h
    have hu : Cc (Fintype.card V) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    have : v ∈ L.toFinset := by rw [h, hu]; exact Finset.mem_univ v
    exact List.mem_toFinset.mp this
  let σ : Fin (Fintype.card V) ≃ V :=
    (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList L hnd hall)
  have hmap : (List.finRange (Fintype.card V)).map σ = L := by
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    simp [σ, List.Nodup.getEquivOfForallMemList]
  refine ⟨σ, ?_⟩
  intro S K _ _ site zs z0 D d hdec hsub ρ hρ
  refine hmain site zs z0 D d hdec (fun k => ?_) ρ hρ
  obtain ⟨u, hu, hiff⟩ := hsub k
  have hinf : u.postorder.map σ <:+: L := by
    rw [← hmap, ← hτ]; exact (LTree.postorder_infix hu).map σ
  obtain ⟨m, n, hmn, hB⟩ := infix_eq_take_sdiff hnd hinf
  refine ⟨m, n, hmn, fun v => ?_⟩
  rw [hiff, ← hL n, ← hL m, ← hB v, List.mem_map]
  constructor
  · intro h; exact ⟨_, h, σ.apply_symm_apply v⟩
  · rintro ⟨a, ha, rfl⟩; simpa using ha

/-- `lowdim_tree_cost_ge` を任意の形の木へ広げた系：帰りがけ順に重複がなく長さ |V| の木 τ0
（ラベルの型 α は任意）について、最小点 p をもつどの配置にも、ラベルから頂点への全単射 g
（帰りがけ順のラベルの集合から V 全体へ）が一つあって、τ0 の各部分木を g で貼った頂点集合を
辺の切断とする多点供給は、ρ_k ≥ 2cΔ ならどの供給点でも P0 を下回らない。
番号づけの仮定 `postorder τ = finRange N` は `LTree.relabel_sub_transfer` で外した。 -/
theorem lowdim_anytree_cost_ge {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (p : F) (hmin : ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖))
    {α : Type*} [DecidableEq α] (τ0 : LTree α)
    (hnd : τ0.postorder.Nodup) (hlen : τ0.postorder.length = Fintype.card V) :
    ∃ g : α → V, Set.BijOn g {a | a ∈ τ0.postorder} Set.univ ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ u, LTree.IsSub u τ0 ∧ ∀ v, site v ∈ D k ↔ v ∈ u.postorder.map g) →
        ∀ ρ : K → ℝ, (∀ k, 2 * (c * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨f, hf, htr⟩ := LTree.relabel_sub_transfer τ0 hnd hlen
  obtain ⟨σ, hσ⟩ := lowdim_tree_cost_ge hSt x y s t hΔ hdeg p hmin (τ0.map f) hf
  refine ⟨σ ∘ f, LTree.relabel_bijOn τ0 f hf σ, ?_⟩
  intro S K _ _ site zs z0 D d hdec hsub ρ hρ
  exact hσ site zs z0 D d hdec (fun k => htr σ (fun v => site v ∈ D k) (hsub k)) ρ hρ

/-- 強い読みの木の族の数：木の形を一つ固定したときの貼り方 σ の数は N!。 -/
theorem tree_family_card {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card (Fin (Fintype.card V) ≃ V) = (Fintype.card V).factorial := by
  rw [Fintype.card_equiv (Fintype.equivFin V).symm, Fintype.card_fin]

/-- 二点（辺一本の木）の族の数：大きさ j の切断全体は C(N, j) ≤ 2^N 個。 -/
theorem two_site_family_card_le {V : Type*} [Fintype V] (j : ℕ) :
    (Finset.powersetCard j (Finset.univ : Finset V)).card ≤ 2 ^ Fintype.card V := by
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_le_two_pow _ _

/-- 強い読みの二点の否定：大きさ j の切断全体という族（C(N, j) ≤ 2^N 個、分解の側が先に出す）の
中に、最小点 p をもつどの配置についても、ρ ≥ cΔ ならどの供給点でも二点供給が P0 を下回らない
切断がある。 -/
theorem strong_two_site_family {c Δ : ℝ} {V : Type u} [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (j : ℕ) (hj : j ≤ Fintype.card V) :
    ∀ (x y : ι → F) (p : F), (∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖)) →
      ∃ C ∈ Finset.powersetCard j (Finset.univ : Finset V), ∀ (z z0 : F) (ρ : ℝ), c * Δ ≤ ρ →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                  + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ := by
  intro x y p hmin
  obtain ⟨C, hC, hcost⟩ := lowdim_two_site_cost_ge hSt x y s t hΔ hdeg p hmin j hj
  exact ⟨C, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hC⟩, hcost⟩


/-! ## ℝ^k の Steinitz の補題（仮定 `hSt` を外す、2026-12-23 (viii) 追記）

筋は Grinberg–Sevastyanov 1980（自分の言葉で組み直した）。良い集合 A とは、|A| ≤ k であるか、
重み 0 ≤ λ ≤ 1、Σ λ_i a_i = 0、Σ λ_i = |A| − k がとれる集合（`GS.Good`）。良い集合の和は
Σ (1 − λ_i) a_i なので長さ kΔ 以下（`GS.good_norm`）。|A| > k の良い集合から一点を除いても
良い（`GS.descend`）：λ を (|A|−1−k)/(|A|−k) 倍し、半端な座標が k+1 個を超える間は
(a_i, 1) ∈ E × ℝ の一次従属の方向に動かして減らし（`GS.frac_reduce`）、k+1 個以下になれば
0 の座標がある（`GS.exists_zero_coord`）。全体（λ ≡ (N−k)/N）から一点ずつ除いて鎖を作る
（`GS.good_chain`）。結論は `steinitzChain_finrank`：有限次元の実ノルム空間 E で
`SteinitzChain E (finrank E)`。 -/
namespace GS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [DecidableEq W]

/-- 重み μ が A の上で許される：0 ≤ μ ≤ 1、Σ μ_i a_i = 0、Σ μ_i = r。 -/
def Feas (a : W → E) (A : Finset W) (r : ℝ) (μ : W → ℝ) : Prop :=
  (∀ i ∈ A, 0 ≤ μ i ∧ μ i ≤ 1) ∧ ∑ i ∈ A, μ i • a i = 0 ∧ ∑ i ∈ A, μ i = r

/-- 半端な座標（0 < μ_i < 1）の集合。 -/
noncomputable def frac (A : Finset W) (μ : W → ℝ) : Finset W := A.filter (fun i => 0 < μ i ∧ μ i < 1)

/-- 半端な座標が finrank + 1 個を超えるなら、(a_i, 1) の一次従属の方向に動かして、
条件を保ったまま半端な座標の集合を真に小さくできる。 -/
theorem frac_reduce [FiniteDimensional ℝ E] (a : W → E) (A : Finset W) (r : ℝ) (μ : W → ℝ)
    (hμ : Feas a A r μ) (hcard : Module.finrank ℝ E + 1 < (frac A μ).card) :
    ∃ μ', Feas a A r μ' ∧ frac A μ' ⊂ frac A μ := by
  obtain ⟨hb, hs1, hs2⟩ := hμ
  set Fr := frac A μ with hFr
  have hFrA : Fr ⊆ A := Finset.filter_subset _ _
  have hmemFr : ∀ i, i ∈ Fr ↔ i ∈ A ∧ 0 < μ i ∧ μ i < 1 := fun i => Finset.mem_filter
  let v : Fr → E × ℝ := fun i => (a i, 1)
  have hni : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hni
  have hg1 : ∑ i, g i • a i = 0 := by
    have := congrArg Prod.fst hg
    simpa [v, Prod.fst_sum] using this
  have hg2 : ∑ i, g i = 0 := by
    have := congrArg Prod.snd hg
    simpa [v, Prod.snd_sum] using this
  let c : W → ℝ := fun w => if h : w ∈ Fr then g ⟨w, h⟩ else 0
  have hcFr : ∀ w, c w ≠ 0 → w ∈ Fr := by
    intro w hw; by_contra h; exact hw (by simp [c, h])
  have hc1 : ∑ i ∈ A, c i • a i = 0 := by
    rw [← Finset.sum_subset hFrA (fun w _ hw => by simp [c, hw]), ← Finset.sum_coe_sort Fr]
    simpa [c] using hg1
  have hc2 : ∑ i ∈ A, c i = 0 := by
    rw [← Finset.sum_subset hFrA (fun w _ hw => by simp [c, hw]), ← Finset.sum_coe_sort Fr]
    simpa [c] using hg2
  set S := Fr.filter (fun i => c i ≠ 0) with hS
  have hSne : S.Nonempty := ⟨i0.1, Finset.mem_filter.mpr ⟨i0.2, by simpa [c] using hi0⟩⟩
  let q : W → ℝ := fun i => if 0 < c i then (1 - μ i) / c i else μ i / (-c i)
  have hqpos : ∀ i ∈ S, 0 < q i := by
    intro i hi
    obtain ⟨hiF, hci⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, h0, h1⟩ := (hmemFr i).mp hiF
    simp only [q]
    split_ifs with hp
    · exact div_pos (by linarith) hp
    · exact div_pos h0 (by
        rcases lt_or_gt_of_ne hci with h | h
        · linarith
        · exact absurd h hp)
  set t := S.inf' hSne q with ht
  obtain ⟨j, hjS, hj⟩ := Finset.exists_mem_eq_inf' hSne q
  have htpos : 0 < t := by rw [ht, hj]; exact hqpos j hjS
  have htle : ∀ i ∈ S, t ≤ q i := fun i hi => Finset.inf'_le _ hi
  let μ' : W → ℝ := fun w => μ w + t * c w
  -- 各座標の範囲
  have hrange : ∀ i ∈ A, 0 ≤ μ' i ∧ μ' i ≤ 1 := by
    intro i hiA
    by_cases hci : c i = 0
    · simp only [μ', hci, mul_zero, add_zero]; exact hb i hiA
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hcFr i hci, hci⟩
      have hti := htle i hiS
      obtain ⟨-, h0, h1⟩ := (hmemFr i).mp (hcFr i hci)
      simp only [q] at hti
      simp only [μ']
      split_ifs at hti with hp
      · rw [le_div_iff₀ hp] at hti
        constructor <;> nlinarith
      · have hn : c i < 0 := lt_of_le_of_ne (not_lt.mp hp) hci
        rw [le_div_iff₀ (by linarith)] at hti
        constructor <;> nlinarith
  refine ⟨μ', ⟨hrange, ?_, ?_⟩, ?_⟩
  · simp only [μ', add_smul, Finset.sum_add_distrib, hs1, zero_add, mul_smul]
    rw [← Finset.smul_sum, hc1, smul_zero]
  · simp only [μ', Finset.sum_add_distrib, hs2, ← Finset.mul_sum, hc2, mul_zero, add_zero]
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j, (Finset.mem_filter.mp hjS).1, ?_⟩
      intro hjF'
      obtain ⟨-, h0, h1⟩ := Finset.mem_filter.mp hjF'
      have hcj := (Finset.mem_filter.mp hjS).2
      have hval : t = q j := hj
      simp only [μ', q] at h0 h1 hval
      split_ifs at hval with hp
      · rw [hval, div_mul_cancel₀ _ hcj] at h1; linarith
      · rw [hval, div_neg, neg_mul, div_mul_cancel₀ _ hcj] at h0
        linarith
    · intro i hi
      obtain ⟨hiA, h0, h1⟩ := Finset.mem_filter.mp hi
      by_cases hci : c i = 0
      · simp only [μ', hci, mul_zero, add_zero] at h0 h1
        exact (hmemFr i).mpr ⟨hiA, h0, h1⟩
      · exact hcFr i hci

/-- 条件を満たす重みは、半端な座標が finrank + 1 個以下のものに取り替えられる。 -/
theorem exists_feas_frac_le [FiniteDimensional ℝ E] (a : W → E) (A : Finset W) (r : ℝ)
    (μ : W → ℝ) (hμ : Feas a A r μ) :
    ∃ μ', Feas a A r μ' ∧ (frac A μ').card ≤ Module.finrank ℝ E + 1 := by
  suffices H : ∀ n, ∀ μ, Feas a A r μ → (frac A μ).card ≤ n →
      ∃ μ', Feas a A r μ' ∧ (frac A μ').card ≤ Module.finrank ℝ E + 1 from H _ μ hμ le_rfl
  intro n
  induction n with
  | zero => intro μ hμ h; exact ⟨μ, hμ, by omega⟩
  | succ n ih =>
    intro μ hμ h
    by_cases hc : (frac A μ).card ≤ Module.finrank ℝ E + 1
    · exact ⟨μ, hμ, hc⟩
    · obtain ⟨μ', h1, h2⟩ := frac_reduce a A r μ hμ (by omega)
      exact ih μ' h1 (by have := Finset.card_lt_card h2; omega)

omit [DecidableEq W] in
/-- 半端な座標が k + 1 個以下で、和が |A| − 1 − k なら、0 の座標がある。 -/
theorem exists_zero_coord (A : Finset W) (μ : W → ℝ) (k : ℕ)
    (hb : ∀ i ∈ A, 0 ≤ μ i ∧ μ i ≤ 1) (hs : ∑ i ∈ A, μ i = (A.card : ℝ) - 1 - k)
    (hf : (frac A μ).card ≤ k + 1) : ∃ i ∈ A, μ i = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set Fr := frac A μ
  have hFrA : Fr ⊆ A := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hFrA (f := μ)
  have hcardr : ((A \ Fr).card : ℝ) + Fr.card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hFrA
  have hout : ((A \ Fr).card : ℝ) ≤ ∑ i ∈ A \ Fr, μ i := by
    have : ∑ i ∈ A \ Fr, (1 : ℝ) ≤ ∑ i ∈ A \ Fr, μ i := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      obtain ⟨hiA, hiF⟩ := Finset.mem_sdiff.mp hi
      have hpos : 0 < μ i := lt_of_le_of_ne (hb i hiA).1 (Ne.symm (hcon i hiA))
      by_contra hlt
      push Not at hlt
      exact hiF (Finset.mem_filter.mpr ⟨hiA, hpos, hlt⟩)
    simpa using this
  have hfr : (Fr.card : ℝ) ≤ k + 1 := by exact_mod_cast hf
  rcases Fr.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty] at hsplit
    rw [he] at hout
    rw [he, Finset.card_empty, Nat.cast_zero] at hcardr
    linarith
  · have hin : 0 < ∑ i ∈ Fr, μ i :=
      Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2.1) hne
    linarith

/-- 重みが下りる一歩：|A| > finrank で、A に (|A| − k) の重みがあれば、ある i を除いた
A \ {i} に (|A| − 1 − k) の重みがある。 -/
theorem descend [FiniteDimensional ℝ E] (a : W → E) (A : Finset W) (l : W → ℝ)
    (hk : Module.finrank ℝ E < A.card)
    (hl : Feas a A ((A.card : ℝ) - Module.finrank ℝ E) l) :
    ∃ i ∈ A, ∃ μ, Feas a (A.erase i) (((A.erase i).card : ℝ) - Module.finrank ℝ E) μ := by
  set k := Module.finrank ℝ E
  set m := A.card
  obtain ⟨hb, hs1, hs2⟩ := hl
  have hmk : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  set s : ℝ := ((m : ℝ) - 1 - k) / ((m : ℝ) - k) with hsdef
  have hpos : 0 < (m : ℝ) - k := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
  have hs1' : s ≤ 1 := by rw [div_le_one hpos]; linarith
  have hF0 : Feas a A ((m : ℝ) - 1 - k) (fun i => s * l i) := by
    refine ⟨fun i hi => ⟨mul_nonneg hs0 (hb i hi).1, ?_⟩, ?_, ?_⟩
    · have := hb i hi; nlinarith
    · simp only [mul_smul]; rw [← Finset.smul_sum, hs1, smul_zero]
    · rw [← Finset.mul_sum, hs2, hsdef, div_mul_cancel₀ _ hpos.ne']
  obtain ⟨μ, ⟨hμb, hμ1, hμ2⟩, hfr⟩ := exists_feas_frac_le a A _ _ hF0
  obtain ⟨i, hiA, hi0⟩ := exists_zero_coord A μ k hμb hμ2 hfr
  refine ⟨i, hiA, μ, fun j hj => hμb j (Finset.mem_of_mem_erase hj), ?_, ?_⟩
  · rw [Finset.sum_erase _ (by rw [hi0, zero_smul])]; exact hμ1
  · rw [Finset.sum_erase _ hi0, Finset.card_erase_of_mem hiA, hμ2,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i, hiA⟩)]
    push_cast; ring

/-- 良い集合：大きさが k 以下か、(|A| − k) の重みがある。 -/
def Good (a : W → E) (k : ℕ) (A : Finset W) : Prop :=
  A.card ≤ k ∨ ∃ l, Feas a A ((A.card : ℝ) - k) l

omit [DecidableEq W] in
/-- 良い集合の和は kΔ 以下。 -/
theorem good_norm (a : W → E) (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (ha : ∀ w, ‖a w‖ ≤ Δ)
    (A : Finset W) (h : Good a k A) : ‖∑ i ∈ A, a i‖ ≤ k * Δ := by
  rcases h with h | ⟨l, hb, hs1, hs2⟩
  · refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun i _ => ha i)) ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΔ
  · have heq : ∑ i ∈ A, a i = ∑ i ∈ A, (1 - l i) • a i := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hs1, sub_zero]
    rw [heq]
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ i ∈ A, ‖(1 - l i) • a i‖ ≤ (1 - l i) * Δ := by
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb i hi).2])]
      exact mul_le_mul_of_nonneg_left (ha i) (by linarith [(hb i hi).2])
    refine le_trans (Finset.sum_le_sum this) (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hs2, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring

/-- 空でない良い集合からは、良さを保って一点を除ける。 -/
theorem good_erase [FiniteDimensional ℝ E] (a : W → E) (A : Finset W)
    (h : Good a (Module.finrank ℝ E) A) (hA : A.Nonempty) :
    ∃ i ∈ A, Good a (Module.finrank ℝ E) (A.erase i) := by
  by_cases hk : A.card ≤ Module.finrank ℝ E
  · obtain ⟨i, hi⟩ := hA
    exact ⟨i, hi, Or.inl (le_trans (Finset.card_erase_le) hk)⟩
  · rcases h with h | ⟨l, hl⟩
    · exact absurd h hk
    · obtain ⟨i, hi, μ, hμ⟩ := descend a A l (by omega) hl
      exact ⟨i, hi, Or.inr ⟨μ, hμ⟩⟩

/-- 良い集合 A（大きさ m）の中に、良い集合の入れ子の鎖（大きさ min i m）がある。 -/
theorem good_chain [FiniteDimensional ℝ E] (a : W → E) :
    ∀ m, ∀ A : Finset W, A.card = m → Good a (Module.finrank ℝ E) A →
      ∃ C : ℕ → Finset W, Monotone C ∧ (∀ i, (C i).card = min i m) ∧ (∀ i, C i ⊆ A)
        ∧ ∀ i, Good a (Module.finrank ℝ E) (C i) := by
  intro m
  induction m with
  | zero =>
    intro A hA _
    refine ⟨fun _ => ∅, fun _ _ _ => le_rfl, fun i => by simp, fun i => Finset.empty_subset _,
      fun i => Or.inl (by simp)⟩
  | succ m ih =>
    intro A hA hg
    obtain ⟨i, hi, hg'⟩ := good_erase a A hg (Finset.card_pos.mp (by omega))
    have hc' : (A.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hA]; rfl
    obtain ⟨C', hmono, hcard, hsub, hgood⟩ := ih (A.erase i) hc' hg'
    refine ⟨fun j => if j ≤ m then C' j else A, ?_, ?_, ?_, ?_⟩
    · intro j j' hjj'
      simp only
      split_ifs with h1 h2 h2
      · exact hmono hjj'
      · exact (hsub j).trans (Finset.erase_subset _ _)
      · omega
      · exact le_rfl
    · intro j
      simp only
      split_ifs with h1
      · rw [hcard]; omega
      · rw [hA]; omega
    · intro j
      simp only
      split_ifs
      · exact (hsub j).trans (Finset.erase_subset _ _)
      · exact le_rfl
    · intro j
      simp only
      split_ifs
      · exact hgood j
      · exact hg

end GS

/-- ℝ^k の Steinitz の補題（Grinberg–Sevastyanov 1980 の筋、自分の言葉で）：有限次元の実ノルム
空間 E では、性質 `SteinitzChain E (finrank E)` が成り立つ。 -/
theorem steinitzChain_finrank.{w, v} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SteinitzChain.{w, v} E (Module.finrank ℝ E) := by
  intro W _ a Δ hΔ ha hsum
  classical
  set k := Module.finrank ℝ E
  set N := Fintype.card W
  have hgood : GS.Good a k Finset.univ := by
    by_cases hk : (Finset.univ : Finset W).card ≤ k
    · exact Or.inl hk
    · right
      have hN : (k : ℝ) < N := by
        have : k < N := by simp only [Finset.card_univ] at hk; omega
        exact_mod_cast this
      have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (Nat.cast_nonneg k) hN
      refine ⟨fun _ => ((N : ℝ) - k) / N, fun i _ => ⟨div_nonneg (by linarith) hNpos.le,
        by rw [div_le_one hNpos]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩, ?_, ?_⟩
      · rw [← Finset.smul_sum, hsum, smul_zero]
      · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hNpos.ne']
  obtain ⟨C, hmono, hcard, -, hg⟩ := GS.good_chain a _ Finset.univ rfl hgood
  refine ⟨C, hmono, fun m => by rw [hcard, Finset.card_univ], fun m => ?_⟩
  exact GS.good_norm a k Δ hΔ ha (C m) (hg m)


/-! ## 仮定 `hSt`・`hmin` を外した系（2026-12-23 (viii) 追記）

`steinitzChain_finrank` で Steinitz の性質が有限次元で証明済みになり（c = finrank F）、
`exists_min_sum_dist` で最小点が有限次元で取れるので、低次元の否定から二つの仮定を外せる。
`_noMin` は最小点を定理の中で取る版（Steinitz の定数 c は仮定のまま。ユークリッドで c を
下げられた場合に使う）、`_fin` は両方を外した版。 -/

/-- 有限次元では、端点までの距離の和の最小点 p がある（辺の両端の形）。 -/
theorem exists_edge_min [FiniteDimensional ℝ F] (x y : ι → F) :
    ∃ p : F, ∀ z, ∑ e, (‖p - x e‖ + ‖p - y e‖) ≤ ∑ e, (‖z - x e‖ + ‖z - y e‖) := by
  obtain ⟨p, hp⟩ := exists_min_sum_dist (Sum.elim x y)
  refine ⟨p, fun z => ?_⟩
  have := hp z
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    using this

/-- `lowdim_two_site_cost_ge` の最小点を中で取った版。 -/
theorem lowdim_two_site_cost_ge_noMin [FiniteDimensional ℝ F] {c Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ) :
    ∀ j ≤ Fintype.card V, ∃ C : Finset V, C.card = j ∧ ∀ (z z0 : F) (ρ : ℝ), c * Δ ≤ ρ →
      ∑ e, ‖x e - y e‖
        ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ := by
  obtain ⟨p, hmin⟩ := exists_edge_min x y
  exact lowdim_two_site_cost_ge hSt x y s t hΔ hdeg p hmin

/-- `lowdim_multi_site_cost_ge` の最小点を中で取った版。 -/
theorem lowdim_multi_site_cost_ge_noMin [FiniteDimensional ℝ F] {c Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ) :
    ∃ Cc : ℕ → Finset V, Monotone Cc ∧ (∀ m, (Cc m).card = min m (Fintype.card V)) ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ m n, m ≤ n ∧ ∀ v, site v ∈ D k ↔ v ∈ Cc n \ Cc m) →
        ∀ ρ : K → ℝ, (∀ k, 2 * (c * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨p, hmin⟩ := exists_edge_min x y
  exact lowdim_multi_site_cost_ge hSt x y s t hΔ hdeg p hmin

/-- `lowdim_tree_cost_ge` の最小点を中で取った版（木の番号づけの仮定 hτ は残る）。 -/
theorem lowdim_tree_cost_ge_noMin [FiniteDimensional ℝ F] {c Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (τ : LTree (Fin (Fintype.card V))) (hτ : τ.postorder = List.finRange (Fintype.card V)) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ u, LTree.IsSub u τ ∧ ∀ v, site v ∈ D k ↔ σ.symm v ∈ u.postorder) →
        ∀ ρ : K → ℝ, (∀ k, 2 * (c * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨p, hmin⟩ := exists_edge_min x y
  exact lowdim_tree_cost_ge hSt x y s t hΔ hdeg p hmin τ hτ

/-- `strong_two_site_family` の最小点を中で取った版：族の中に、どの配置についても
（最小点の仮定なしで）二点供給が P0 を下回らない切断がある。 -/
theorem strong_two_site_family_noMin [FiniteDimensional ℝ F] {c Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (hSt : SteinitzChain.{u} F c) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (j : ℕ) (hj : j ≤ Fintype.card V) :
    ∀ (x y : ι → F),
      ∃ C ∈ Finset.powersetCard j (Finset.univ : Finset V), ∀ (z z0 : F) (ρ : ℝ), c * Δ ≤ ρ →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                  + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ := by
  intro x y
  obtain ⟨p, hmin⟩ := exists_edge_min x y
  exact strong_two_site_family hSt s t hΔ hdeg j hj x y p hmin

/-- 有限次元（次元 k）の、Steinitz・最小点の仮定なしの二点の否定：ρ ≥ kΔ。 -/
theorem lowdim_two_site_cost_ge_fin [FiniteDimensional ℝ F] {Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ) :
    ∀ j ≤ Fintype.card V, ∃ C : Finset V, C.card = j ∧ ∀ (z z0 : F) (ρ : ℝ),
      (Module.finrank ℝ F : ℝ) * Δ ≤ ρ →
      ∑ e, ‖x e - y e‖
        ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ :=
  lowdim_two_site_cost_ge_noMin steinitzChain_finrank x y s t hΔ hdeg

/-- 有限次元（次元 k）の、Steinitz・最小点の仮定なしの木（区間）の否定：ρ_k ≥ 2kΔ。 -/
theorem lowdim_multi_site_cost_ge_fin [FiniteDimensional ℝ F] {Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ) :
    ∃ Cc : ℕ → Finset V, Monotone Cc ∧ (∀ m, (Cc m).card = min m (Fintype.card V)) ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ m n, m ≤ n ∧ ∀ v, site v ∈ D k ↔ v ∈ Cc n \ Cc m) →
        ∀ ρ : K → ℝ, (∀ k, 2 * ((Module.finrank ℝ F : ℝ) * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ :=
  lowdim_multi_site_cost_ge_noMin steinitzChain_finrank x y s t hΔ hdeg

/-- 有限次元（次元 k）の、Steinitz・最小点の仮定なしの木の形の否定：ρ_k ≥ 2kΔ
（木の番号づけの仮定 hτ は残る）。 -/
theorem lowdim_tree_cost_ge_fin [FiniteDimensional ℝ F] {Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (τ : LTree (Fin (Fintype.card V))) (hτ : τ.postorder = List.finRange (Fintype.card V)) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ u, LTree.IsSub u τ ∧ ∀ v, site v ∈ D k ↔ σ.symm v ∈ u.postorder) →
        ∀ ρ : K → ℝ, (∀ k, 2 * ((Module.finrank ℝ F : ℝ) * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ :=
  lowdim_tree_cost_ge_noMin steinitzChain_finrank x y s t hΔ hdeg τ hτ

/-- 有限次元（次元 k）の、Steinitz・最小点・木の番号づけの仮定なしの、任意の形の木の否定：
帰りがけ順に重複がなく長さ |V| の木 τ0 について、ラベルから頂点への全単射 g が一つあって、
τ0 の各部分木を g で貼った頂点集合を切断とする多点供給は、ρ_k ≥ 2kΔ なら P0 を下回らない。 -/
theorem lowdim_anytree_cost_ge_fin [FiniteDimensional ℝ F] {Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (x y : ι → F) (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    {α : Type*} [DecidableEq α] (τ0 : LTree α)
    (hnd : τ0.postorder.Nodup) (hlen : τ0.postorder.length = Fintype.card V) :
    ∃ g : α → V, Set.BijOn g {a | a ∈ τ0.postorder} Set.univ ∧
      ∀ {S K : Type*} [Fintype K] [DecidableEq S] (site : V → S) (zs : S → F) (z0 : F)
        (D : K → Finset S) (d : K → F),
        (∀ j, zs j - z0 = ∑ k, (if j ∈ D k then d k else 0)) →
        (∀ k, ∃ u, LTree.IsSub u τ0 ∧ ∀ v, site v ∈ D k ↔ v ∈ u.postorder.map g) →
        ∀ ρ : K → ℝ, (∀ k, 2 * ((Module.finrank ℝ F : ℝ) * Δ) ≤ ρ k) →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, (‖zs (site (s e)) - x e‖ + ‖zs (site (t e)) - y e‖) + ∑ k, ρ k * ‖d k‖ := by
  obtain ⟨f, hf, htr⟩ := LTree.relabel_sub_transfer τ0 hnd hlen
  obtain ⟨σ, hσ⟩ := lowdim_tree_cost_ge_fin x y s t hΔ hdeg (τ0.map f) hf
  refine ⟨σ ∘ f, LTree.relabel_bijOn τ0 f hf σ, ?_⟩
  intro S K _ _ site zs z0 D d hdec hsub ρ hρ
  exact hσ site zs z0 D d hdec (fun k => htr σ (fun v => site v ∈ D k) (hsub k)) ρ hρ

/-- 有限次元（次元 k）の、Steinitz・最小点の仮定なしの強い読みの二点の否定：ρ ≥ kΔ。 -/
theorem strong_two_site_family_fin [FiniteDimensional ℝ F] {Δ : ℝ} {V : Type u}
    [DecidableEq V] [Fintype V]
    (s t : ι → V) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ v, (((Finset.univ.filter (fun e => s e = v)).card
                  + (Finset.univ.filter (fun e => t e = v)).card : ℕ) : ℝ) ≤ Δ)
    (j : ℕ) (hj : j ≤ Fintype.card V) :
    ∀ (x y : ι → F),
      ∃ C ∈ Finset.powersetCard j (Finset.univ : Finset V), ∀ (z z0 : F) (ρ : ℝ),
        (Module.finrank ℝ F : ℝ) * Δ ≤ ρ →
        ∑ e, ‖x e - y e‖
          ≤ ∑ e, ((if s e ∈ C then ‖z - x e‖ else ‖z0 - x e‖)
                  + (if t e ∈ C then ‖z - y e‖ else ‖z0 - y e‖)) + ρ * ‖z - z0‖ :=
  strong_two_site_family_noMin steinitzChain_finrank s t hΔ hdeg j hj

end DIMENTION
