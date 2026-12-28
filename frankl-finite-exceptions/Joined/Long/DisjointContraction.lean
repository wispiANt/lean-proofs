module

public import Joined.ActualCentralResidual
public import Joined.HiddenFieldCoordinates
public import Joined.Last.LevelsD
public import Joined.PrivateProjectionEnergy

@[expose] public section

open Finset Last.Lev Window WindowRanks
open scoped BigOperators InnerProductSpace

namespace WindowLong

theorem disjoint_degree_zero {Λ : Type*} [DecidableEq Λ]
    (I : Finset Λ) (b : ℕ) (g : Finset Λ → ℝ)
    (h : ∑ X ∈ I.powersetCard b, g X = 0) : pr I b 0 (res I b g) = 0 := by
  rw [pr_apply,V_zero]
  have hz : res I b g ∈ (V I b 1)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    have hsub : V I b 1 ≤ (Submodule.span ℝ {res I b g})ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨J,⟨_,hJ⟩,rfl⟩
      have hempty : J = ∅ := Finset.card_eq_zero.1 (by omega)
      subst J
      apply (Submodule.mem_orthogonal _ _).2
      intro y hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [inner_smul_left,inner_res]
      simp [sub,h]
    intro y hy
    have hz := (Submodule.mem_orthogonal _ _).1 (hsub hy) (res I b g)
      (Submodule.mem_span_singleton_self _)
    rw [← real_inner_comm]
    exact hz
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hz]
  simp

/-- The multiplier of degree one of the average over disjoint rows. -/
noncomputable def disjointRate (n k p : ℕ) : ℝ := ((k:ℝ)/(n-p:ℕ))*((p:ℝ)/(n-k:ℕ))

theorem tsq_le_rate {n k p j : ℕ} (h : k + p ≤ n) (hk : k < n) (hp : p < n) :
    tsq p k n j ≤ 1 ∧ (1 ≤ j → tsq p k n j ≤ disjointRate n k p) := by
  have hc₀ : 0 ≤ (k:ℝ)/(n-p:ℕ) := by positivity
  have hd₀ : 0 ≤ (p:ℝ)/(n-k:ℕ) := by positivity
  have hc₁ : (k:ℝ)/(n-p:ℕ) ≤ 1 := (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hp)).2
    (by exact_mod_cast (show k ≤ n-p by omega))
  have hd₁ : (p:ℝ)/(n-k:ℕ) ≤ 1 := (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hk)).2
    (by exact_mod_cast (show p ≤ n-k by omega))
  have hc := cf_le (j := j) (show p + k ≤ n by omega) hp
  have hd := cf_le (j := j) h hk
  refine ⟨mul_le_one₀ (hc.trans (pow_le_one₀ hc₀ hc₁)) (cf_nonneg _ _ _ _)
    (hd.trans (pow_le_one₀ hd₀ hd₁)), fun hj => ?_⟩
  exact mul_le_mul (hc.trans ((pow_le_pow_of_le_one hc₀ hc₁ hj).trans_eq (pow_one _)))
    (hd.trans ((pow_le_pow_of_le_one hd₀ hd₁ hj).trans_eq (pow_one _))) (cf_nonneg _ _ _ _) hc₀

theorem disjoint_average_le {n k p : ℕ} (h : k + p ≤ n) (hk : k < n) (hp : p < n)
    (g : Row n → ℝ) : ms univ k (dis univ p g) ≤ ms univ p g := by
  have hc : (univ : Finset (Fin n)).card = n := by simp
  rw [ms_dis (by rwa [hc]), ms_split (B := p)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [hc]
  exact mul_le_of_le_one_left (sq_nonneg _) (tsq_le_rate h hk hp).1

theorem disjoint_average_centered {n k p : ℕ} (h : k + p ≤ n) (hk : k < n) (hp : p < n)
    (g : Row n → ℝ) (hg : ∑ X ∈ (univ : Row n).powersetCard p, g X = 0) :
    ms univ k (dis univ p g) ≤ disjointRate n k p * ms univ p g := by
  have hc : (univ : Finset (Fin n)).card = n := by simp
  rw [ms_dis (by rwa [hc]), ms_split (B := p), ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [hc]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [disjoint_degree_zero univ p g hg]
  · exact mul_le_mul_of_nonneg_right ((tsq_le_rate h hk hp).2 hj) (sq_nonneg _)

theorem variance_le {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) (c : ℝ) :
    𝔼 x ∈ s, (f x - 𝔼 y ∈ s, f y)^2 ≤ 𝔼 x ∈ s, (f x - c)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · set μ := 𝔼 y ∈ s, f y with hμ
    have h (x : Ω) : (f x - c)^2 = (f x - μ)^2 + 2 * (μ - c) * (f x - μ) + (μ - c)^2 := by ring
    simp only [h, expect_add_distrib, ← mul_expect, expect_sub_distrib, expect_const hs]
    rw [← hμ]; nlinarith only [sq_nonneg (μ - c)]

theorem sq_expect_le {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) :
    (𝔼 x ∈ s, f x)^2 ≤ 𝔼 x ∈ s, (f x)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · set μ := 𝔼 y ∈ s, f y with hμ
    have h : 0 ≤ 𝔼 x ∈ s, (f x - μ)^2 := expect_nonneg fun _ _ => sq_nonneg _
    have h' (x : Ω) : (f x - μ)^2 = (f x)^2 - 2 * μ * f x + μ^2 := by ring
    simp only [h', expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const hs] at h
    rw [← hμ] at h; nlinarith only [h]

/-- Two parts: the variance of the average over a disjoint pair of rows. -/
theorem disjoint_product_variance {m N k l p q : ℕ} (h₁ : k + p ≤ m) (hk : k < m) (hp : p < m)
    (h₂ : l + q ≤ N) (hl : l < N) (hq : q < N) (g : Row m → Row N → ℝ) (c : ℝ) :
    𝔼 X ∈ (univ : Row m).powersetCard k, 𝔼 U ∈ (univ : Row N).powersetCard l,
      ((𝔼 Y ∈ (univ \ X).powersetCard p, 𝔼 Z ∈ (univ \ U).powersetCard q, g Y Z) -
        𝔼 Y ∈ (univ : Row m).powersetCard p, 𝔼 Z ∈ (univ : Row N).powersetCard q, g Y Z)^2 ≤
      2 * (disjointRate m k p + disjointRate N l q) *
        𝔼 Y ∈ (univ : Row m).powersetCard p, 𝔼 Z ∈ (univ : Row N).powersetCard q,
          (g Y Z - c)^2 := by
  set A := (univ : Row m).powersetCard p
  set B := (univ : Row N).powersetCard q
  set A' := (univ : Row m).powersetCard k
  set B' := (univ : Row N).powersetCard l
  have hA : A.Nonempty := powersetCard_nonempty.mpr (by simpa using hp.le)
  have hB : B.Nonempty := powersetCard_nonempty.mpr (by simpa using hq.le)
  have hA' : A'.Nonempty := powersetCard_nonempty.mpr (by simpa using hk.le)
  let h (Z : Row N) := 𝔼 Y ∈ A, g Y Z
  let μ := 𝔼 Z ∈ B, h Z
  set V := 𝔼 Y ∈ A, 𝔼 Z ∈ B, (g Y Z - c)^2 with hV
  have hμ : 𝔼 Y ∈ A, 𝔼 Z ∈ B, g Y Z = μ := expect_comm _ _ _
  let a (X : Row m) (Z : Row N) := dis univ p (fun Y => g Y Z - h Z) X
  let d (U : Row N) := dis univ q (fun Z => h Z - μ) U
  have ha (Z : Row N) : 𝔼 X ∈ A', (a X Z)^2 ≤ disjointRate m k p * 𝔼 Y ∈ A, (g Y Z - c)^2 := by
    refine (disjoint_average_centered h₁ hk hp (fun Y => g Y Z - h Z) ?_).trans
      (mul_le_mul_of_nonneg_left (variance_le A (fun Y => g Y Z) c)
        (by unfold disjointRate; positivity))
    change ∑ Y ∈ A, (g Y Z - h Z) = 0
    rw [sum_sub_distrib, sum_const, card_smul_expect, sub_self]
  have hd : 𝔼 U ∈ B', (d U)^2 ≤ disjointRate N l q * V := by
    refine (disjoint_average_centered h₂ hl hq (fun Z => h Z - μ) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by unfold disjointRate; positivity))
    · change ∑ Z ∈ B, (h Z - μ) = 0
      rw [sum_sub_distrib, sum_const, card_smul_expect, sub_self]
    · refine (variance_le B h c).trans ?_
      rw [hV, expect_comm]
      refine expect_le_expect fun Z _ => ?_
      have : h Z - c = 𝔼 Y ∈ A, (g Y Z - c) := by rw [expect_sub_distrib, expect_const hA]
      rw [this]
      exact sq_expect_le A _
  have hsplit (X : Row m) (hX : X ∈ A') (U : Row N) (hU : U ∈ B') :
      (𝔼 Y ∈ (univ \ X).powersetCard p, 𝔼 Z ∈ (univ \ U).powersetCard q, g Y Z) - μ =
        dis univ q (a X) U + d U := by
    have e1 : ((univ \ X).powersetCard p).Nonempty := powersetCard_nonempty.mpr (by
      rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, (mem_powersetCard.mp hX).2]; omega)
    have e2 : ((univ \ U).powersetCard q).Nonempty := powersetCard_nonempty.mpr (by
      rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, (mem_powersetCard.mp hU).2]; omega)
    simp only [a, d, dis_apply]
    rw [← expect_add_distrib, expect_comm]
    simp only [expect_sub_distrib, expect_const e1, expect_const e2, expect_add_distrib]
    ring
  rw [hμ]
  calc 𝔼 X ∈ A', 𝔼 U ∈ B', ((𝔼 Y ∈ (univ \ X).powersetCard p,
        𝔼 Z ∈ (univ \ U).powersetCard q, g Y Z) - μ)^2
      ≤ 𝔼 X ∈ A', 𝔼 U ∈ B', (2 * (dis univ q (a X) U)^2 + 2 * (d U)^2) := by
        refine expect_le_expect fun X hX => expect_le_expect fun U hU => ?_
        rw [hsplit X hX U hU]
        nlinarith only [sq_nonneg (dis univ q (a X) U - d U)]
    _ = 2 * (𝔼 X ∈ A', 𝔼 U ∈ B', (dis univ q (a X) U)^2) + 2 * 𝔼 U ∈ B', (d U)^2 := by
        simp only [expect_add_distrib, ← mul_expect, expect_const hA']
    _ ≤ 2 * (disjointRate m k p * V) + 2 * (disjointRate N l q * V) := by
        have h3 : 𝔼 X ∈ A', 𝔼 U ∈ B', (dis univ q (a X) U)^2 ≤ disjointRate m k p * V := by
          refine (expect_le_expect fun X _ => disjoint_average_le h₂ hl hq (a X)).trans ?_
          change 𝔼 X ∈ A', 𝔼 Z ∈ B, (a X Z)^2 ≤ _
          rw [expect_comm, hV, expect_comm A B, mul_expect]
          exact expect_le_expect fun Z _ => ha Z
        linarith
    _ = _ := by ring

theorem central_orders_expect {a : Parameters} {b : Split a} (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (f : Row b.m → Row b.N → ℝ) :
    𝔼 o : ChainOrders b, f (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g) =
      𝔼 X ∈ slice b.m b.K, 𝔼 U ∈ slice b.N b.g, f X U := by
  rw [← univ_product_univ, expect_product,
    ← uniform_order_prefix hk (fun X => 𝔼 U ∈ slice b.N b.g, f X U)]
  exact expect_congr rfl fun o _ => uniform_order_prefix hl (f (orderedPrefix o b.K))

/-- An avoiding field at the central ranks is close to its mean. -/
theorem avoiding_central_variance {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (F : HiddenField a) (hF : F.mode = .avoids)
    (h₁ : b.K + F.insideSize ≤ b.m) (hk : b.K < b.m) (hp : F.insideSize < b.m)
    (h₂ : b.g + F.outsideSize ≤ b.N) (hl : b.g < b.N) (hq : F.outsideSize < b.N) :
    ∃ μ : ℝ, 𝔼 o : ChainOrders b, (F.value b ((chainOfOrders o).row 0) - μ)^2 ≤
      2 * (disjointRate b.m b.K F.insideSize + disjointRate b.N b.g F.outsideSize) *
        (F.deviation b)^2 := by
  have hrow (n p : ℕ) (X : Row n) :
      hiddenPartRows .avoids p X = (univ \ X).powersetCard p := by
    ext Y
    simp only [hiddenPartRows, mem_filter, slice, mem_powersetCard, subset_univ, true_and,
      subset_sdiff, disjoint_comm, and_comm]
  have h := disjoint_product_variance h₁ hk hp h₂ hl hq
    (fun Y Z => F.test (rankPairRow b hm (Y, Z))) F.center
  refine ⟨𝔼 Y ∈ (univ : Row b.m).powersetCard F.insideSize,
      𝔼 Z ∈ (univ : Row b.N).powersetCard F.outsideSize, F.test (rankPairRow b hm (Y, Z)),
      le_trans (le_of_eq ?_) (h.trans_eq ?_)⟩
  · have e (o : ChainOrders b) : (chainOfOrders o).row 0 =
        rankPairRow b hm (orderedPrefix o.1 b.K, orderedPrefix o.2 b.g) := by
      rw [chain_row_prefix hm]
      simp only [Int.add_zero, Int.sub_zero, Int.toNat_natCast, rank_pair_inside_eq,
        rank_pair_outside_eq, rankPairRow]
    simp only [e, hidden_field_value_coordinates b hm, hF, hrow]
    exact central_orders_expect hk.le hl.le (fun X U =>
      ((𝔼 Y ∈ (univ \ X).powersetCard F.insideSize, 𝔼 Z ∈ (univ \ U).powersetCard F.outsideSize,
        F.test (rankPairRow b hm (Y, Z))) - 𝔼 Y ∈ (univ : Row b.m).powersetCard F.insideSize,
        𝔼 Z ∈ (univ : Row b.N).powersetCard F.outsideSize, F.test (rankPairRow b hm (Y, Z)))^2)
  · rw [hidden_field_deviation_coordinates b hm]; rfl

end WindowLong
