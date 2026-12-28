module

public import Joined.PrefixConditionalProjection

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Conditional mean of the private cutoff residual given both sets
of labels in the central observation. -/
noncomputable def centralResidualMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (μ : ℝ) (c : Fin a.n → ℝ) (U : Row b.m) (V : Row b.N) : ℝ :=
  Last.Lev.realExpect (univ.filter (fun o : ChainOrders b =>
    orderedPrefix o.1 b.K = U ∧ orderedPrefix o.2 b.g = V)) (fun o =>
      ∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0)))

private theorem central_row_rank_pair {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) :
    (chainOfOrders o).row 0 = rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
  rw [chain_row_prefix hm]
  simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast,rank_pair_inside_eq,rank_pair_outside_eq,
    rankPairRow]

private theorem central_order_pairing {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (g : Row b.m → Row b.N → ℝ) :
    (𝔼 o : ChainOrders b,
      (∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0)))*
      g (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g)) =
    𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, centralResidualMean f μ c U V*g U V := by
  rw [central_row_conditioned_mean hk hl]
  apply expect_congr rfl
  intro U _
  apply expect_congr rfl
  intro V _
  have H (o : ChainOrders b) (ho : o ∈ univ.filter (fun o : ChainOrders b =>
      orderedPrefix o.1 b.K = U ∧ orderedPrefix o.2 b.g = V)) :
      g (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g) = g U V := by
    have h := (mem_filter.mp ho).2
    rw [h.1,h.2]
  rw [expect_congr rfl (fun o ho => congrArg _ (H o ho)),← expect_mul]
  rfl

private theorem central_residual_ambient_label {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hP : f.Projected μ c) (x : Fin a.n) :
    (𝔼 o : ChainOrders b, if x ∈ (chainOfOrders o).row 0 then
      ∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0))
      else 0) = 0 := by
  classical
  let I := initialSegment a.n b.m
  let R (o : ChainOrders b) := ∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0))
  have hMean : (𝔼 o : ChainOrders b, R o) = 0 := by
    simpa only [PrivateRankTests.average,Window.expectation,expect_eq_sum_div_card,R] using hP.2.1
  obtain ⟨P,k,hx,hPart,hSize⟩ :
      ∃ (P : Row a.n) (k : ℕ), x ∈ P ∧ (P = I ∨ P = Iᶜ) ∧
        ∀ o : ChainOrders b, (((chainOfOrders o).row 0) ∩ P).card = k := by
    by_cases hx : x ∈ I
    · refine ⟨I,b.K,hx,Or.inl rfl,fun o => ?_⟩
      rw [central_row_rank_pair hm,rankPairRow_inside,card_map]
      exact prefix_permutation_card o.1 hk
    · refine ⟨Iᶜ,b.g,mem_compl.mpr hx,Or.inr rfl,fun o => ?_⟩
      have he (X : Row a.n) : X ∩ Iᶜ = X \ I := by ext y; simp
      rw [he,central_row_rank_pair hm,rankPairRow_outside,card_map]
      exact prefix_permutation_card o.2 hl
  let d := centeredMembership P x
  have hD : CenteredOnParts b d := by
    change (∑ y ∈ I, d y) = 0 ∧ (∑ y ∈ Iᶜ, d y) = 0
    rcases hPart with he | he
    · exact ⟨by rw [← he]; exact centered_membership_sum P x hx,
        centered_membership_sum_disjoint P Iᶜ x (by rw [he]; exact disjoint_compl_left)⟩
    · exact ⟨centered_membership_sum_disjoint P I x (by rw [he]; exact disjoint_compl_right),
        by rw [← he]; exact centered_membership_sum P x hx⟩
  have hOr : (𝔼 o : ChainOrders b, R o*score d ((chainOfOrders o).row 0)) = 0 := by
    simpa only [PrivateRankTests.average,Window.expectation,expect_eq_sum_div_card,R,
      sum_mul,mul_assoc] using hP.2.2 d hD
  have he (o : ChainOrders b) : R o*score d ((chainOfOrders o).row 0) =
      (if x ∈ (chainOfOrders o).row 0 then R o else 0)-(k : ℝ)/P.card*R o := by
    rw [centered_membership_score P _ x hx,hSize o]
    split_ifs <;> ring
  simp_rw [he,expect_sub_distrib,← mul_expect,hMean,mul_zero,sub_zero] at hOr
  exact hOr

/-- The actual central residual is orthogonal to every degree-zero and
degree-one indicator in either part, as required by the split variance
bound. -/
theorem actual_central_residual_indicator_pairing {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hP : f.Projected μ c) :
    (∀ J : Row b.m, J.card ≤ 1 →
      (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        if J ⊆ U then centralResidualMean f μ c U V else 0) = 0) ∧
    (∀ J : Row b.N, J.card ≤ 1 →
      (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        if J ⊆ V then centralResidualMean f μ c U V else 0) = 0) := by
  classical
  let R (o : ChainOrders b) := ∑ u, f.weight u*((f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0))
  have hMean : (𝔼 o : ChainOrders b, R o) = 0 := by
    simpa only [PrivateRankTests.average,Window.expectation,expect_eq_sum_div_card,R] using hP.2.1
  have hI (J : Row b.m) (hJ : J.card ≤ 1) :
      (𝔼 o : ChainOrders b, if J ⊆ orderedPrefix o.1 b.K then R o else 0) = 0 := by
    by_cases h : J = ∅
    · simpa [h] using hMean
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      have hs : J = {x} := by
        ext y
        simp only [mem_singleton]
        exact ⟨fun hy => card_le_one.mp hJ y hy x hx,fun hy => hy.symm ▸ hx⟩
      have hLabel (o : ChainOrders b) :
          rankPairInside b hm x ∈ (chainOfOrders o).row 0 ↔ x ∈ orderedPrefix o.1 b.K := by
        have hA : rankPairInside b hm x ∈ initialSegment a.n b.m :=
          (initialSegment a.n b.m).orderEmbOfFin_mem (card_initialSegment hm) x
        have he : rankPairInside b hm x ∈ (chainOfOrders o).row 0 ↔
            rankPairInside b hm x ∈ (chainOfOrders o).row 0 ∩ initialSegment a.n b.m := by
          simp [hA]
        rw [he,central_row_rank_pair hm,rankPairRow_inside,mem_map]
        exact ⟨fun ⟨y,hy,he⟩ => (rankPairInside b hm).injective he ▸ hy,fun hX => ⟨x,hX,rfl⟩⟩
      simpa only [hs,singleton_subset_iff,hLabel,R] using
        central_residual_ambient_label f hm hk hl μ c hP (rankPairInside b hm x)
  have hO (J : Row b.N) (hJ : J.card ≤ 1) :
      (𝔼 o : ChainOrders b, if J ⊆ orderedPrefix o.2 b.g then R o else 0) = 0 := by
    by_cases h : J = ∅
    · simpa [h] using hMean
    · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      have hs : J = {x} := by
        ext y
        simp only [mem_singleton]
        exact ⟨fun hy => card_le_one.mp hJ y hy x hx,fun hy => hy.symm ▸ hx⟩
      have hLabel (o : ChainOrders b) :
          rankPairOutside b hm x ∈ (chainOfOrders o).row 0 ↔ x ∈ orderedPrefix o.2 b.g := by
        have hA : rankPairOutside b hm x ∉ initialSegment a.n b.m := by
          apply mem_compl.mp
          exact ((initialSegment a.n b.m)ᶜ).orderEmbOfFin_mem (by
            rw [card_compl,Fintype.card_fin,card_initialSegment hm]; rfl) x
        have he : rankPairOutside b hm x ∈ (chainOfOrders o).row 0 ↔
            rankPairOutside b hm x ∈ (chainOfOrders o).row 0 \ initialSegment a.n b.m := by
          simp [hA]
        rw [he,central_row_rank_pair hm,rankPairRow_outside,mem_map]
        exact ⟨fun ⟨y,hy,he⟩ => (rankPairOutside b hm).injective he ▸ hy,fun hX => ⟨x,hX,rfl⟩⟩
      simpa only [hs,singleton_subset_iff,hLabel,R] using
        central_residual_ambient_label f hm hk hl μ c hP (rankPairOutside b hm x)
  constructor
  · intro J hJ
    have H := central_order_pairing f hk hl μ c (fun U _ => if J ⊆ U then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at H
    exact H.symm.trans (hI J hJ)
  · intro J hJ
    have H := central_order_pairing f hk hl μ c (fun _ V => if J ⊆ V then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at H
    exact H.symm.trans (hO J hJ)

end WindowRanks
