module

public import Joined.CentralResidualMoments
public import Joined.FiniteConditionalPairVariance
public import Joined.FrozenSplitCenterLower
public import Joined.FrozenSplitProjectionBound

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 800000

private theorem residual_variance_nonneg {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (μ : ℝ) (c : Fin a.n → ℝ)
    (U : Row b.m) (V : Row b.N) :
    0 ≤ centralResidualVariance f μ c U V :=
  expect_nonneg fun _ _ => sum_nonneg fun u _ => mul_nonneg (hf.1 u) (sq_nonneg _)

/-- The actual residual second moment is at most twice the squared
error for two disjoint central rows against any aggregate statistic.
This is the variance step of Section 24.3(5) on the actual orders. -/
theorem actual_central_residual_pair_variance {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hk : 0 < b.K) (hl : 0 < b.g) (hI : 9*b.K ≤ b.m) (hO : 9*b.g ≤ b.N)
    (μ : ℝ) (c : Fin a.n → ℝ) (hP : f.Projected μ c)
    (C : Row b.m → Row b.N → ℝ) :
    let R (o : ChainOrders b) (u : Fin f.count) :=
      (f.cutoff o u : ℝ)-μ-score c ((chainOfOrders o).row 0)
    f.average (fun o u => (R o u)^2) ≤
    2*(𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*
      (R o.1 u+R o.2 v-C (orderedPrefix o.1.1 b.K ∪ orderedPrefix o.2.1 b.K)
        (orderedPrefix o.1.2 b.g ∪ orderedPrefix o.2.2 b.g))^2) := by
  classical
  intro R
  let G := centralResidualMean f μ c
  let W := centralResidualVariance f μ c
  let k := b.K
  let l := b.g
  let P (A : Row b.m) := A.powersetCard k
  let Q (B : Row b.N) := B.powersetCard l
  let S := slice b.m (k+k)
  let T := slice b.N (l+l)
  let J (o : ChainOrders b) (p : ChainOrders b) :=
    ∑ u, ∑ v, f.weight u*f.weight v*
    (R o u+R p v-C (orderedPrefix o.1 k ∪ orderedPrefix p.1 k)
      (orderedPrefix o.2 l ∪ orderedPrefix p.2 l))^2
  have hLaw := central_pair_conditional_mean hm (by omega) (by omega) J
  have hG := actual_central_residual_indicator_pairing f hm (by omega) (by omega) μ c hP
  have hSplit := frozen_split_projected_residual_variance hk hl hI hO G hG.1 hG.2
  have hBounds (A : Row b.m) (hA : A ∈ S) (B : Row b.N) (hB : B ∈ T)
      (U : Row b.m) (hU : U ∈ P A) (V : Row b.N) (hV : V ∈ Q B) :
      W U V+(G U V+G (A \ U) (B \ V)-C A B)^2 ≤
        𝔼 o ∈ centralOrderFiber b U V, 𝔼 p ∈ centralOrderFiber b (A \ U) (B \ V), J o p := by
    have hU' : U ∈ slice b.m k := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU).2⟩
    have hV' : V ∈ slice b.N l := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV).2⟩
    have hAU : A \ U ∈ slice b.m k := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hU).1,(mem_powersetCard.mp hA).2,
        (mem_powersetCard.mp hU).2,Nat.add_sub_cancel]
    have hBV : B \ V ∈ slice b.N l := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hV).1,(mem_powersetCard.mp hB).2,
        (mem_powersetCard.mp hV).2,Nat.add_sub_cancel]
    let L₁ := centralOrderFiber b U V
    let L₂ := centralOrderFiber b (A \ U) (B \ V)
    have hM (o : ChainOrders b) (ho : o ∈ L₁) (p : ChainOrders b) (hp : p ∈ L₂) :
        J o p = ∑ u, ∑ v, f.weight u*f.weight v*(R o u+R p v-C A B)^2 := by
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp ho).2
      obtain ⟨h₃,h₄⟩ := (mem_filter.mp hp).2
      dsimp only [J,k,l]
      rw [h₁,h₂,h₃,h₄,union_sdiff_of_subset (mem_powersetCard.mp hU).1,
        union_sdiff_of_subset (mem_powersetCard.mp hV).1]
    rw [expect_congr (s := L₁) rfl (fun o ho => expect_congr (s := L₂) rfl (hM o ho))]
    have H := conditional_pair_variance_identity L₁ L₂
      (central_order_fiber_nonempty (by omega) (by omega) U V hU' hV')
      (central_order_fiber_nonempty (by omega) (by omega) (A \ U) (B \ V) hAU hBV)
      f.weight f.weight hf.2.1 hf.2.1 R R (C A B)
    change _ = W U V+W (A \ U) (B \ V)+(G U V+G (A \ U) (B \ V)-C A B)^2 at H
    rw [H]
    linarith only [residual_variance_nonneg f hf μ c (A \ U) (B \ V)]
  have hLower (A : Row b.m) (hA : A ∈ S) (B : Row b.N) (hB : B ∈ T) :
      (𝔼 U ∈ P A, 𝔼 V ∈ Q B, W U V) +
      (𝔼 U ∈ P A, 𝔼 V ∈ Q B, (frozenSplitCentered k l G A B U V)^2) ≤
      𝔼 U ∈ P A, 𝔼 V ∈ Q B, 𝔼 o ∈ centralOrderFiber b U V,
        𝔼 p ∈ centralOrderFiber b (A \ U) (B \ V), J o p := by
    have hc :
        (𝔼 U ∈ P A, 𝔼 V ∈ Q B, (frozenSplitCentered k l G A B U V)^2) ≤
        𝔼 U ∈ P A, 𝔼 V ∈ Q B, (G U V+G (A \ U) (B \ V)-C A B)^2 :=
      frozen_split_centered_variance_lower (k := k) (l := l) A B (mem_powersetCard.mp hA).2
        (mem_powersetCard.mp hB).2 G (C A B)
    calc
      _ ≤ (𝔼 U ∈ P A, 𝔼 V ∈ Q B, W U V) +
            (𝔼 U ∈ P A, 𝔼 V ∈ Q B, (G U V+G (A \ U) (B \ V)-C A B)^2) :=
        add_le_add (le_refl (𝔼 U ∈ P A, 𝔼 V ∈ Q B, W U V)) hc
      _ = 𝔼 U ∈ P A, 𝔼 V ∈ Q B, (W U V+(G U V+G (A \ U) (B \ V)-C A B)^2) := by
        simp only [expect_add_distrib]
      _ ≤ _ := expect_le_expect (s := P A) (fun U hU =>
        expect_le_expect (s := Q B) (fun V hV => hBounds A hA B hB U hU V hV))
  have hE := expect_le_expect (s := S) (fun A hA => expect_le_expect (s := T) (hLower A hA))
  simp only [expect_add_distrib] at hE
  rw [split_product_first_marginal (show k+k ≤ b.m by dsimp [k]; omega)
    (show l+l ≤ b.N by dsimp [l]; omega) W,← hLaw] at hE
  have hW : 0 ≤ 𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, W U V :=
    expect_nonneg fun U _ => expect_nonneg fun V _ => residual_variance_nonneg f hf μ c U V
  change f.average (fun o u => (R o u)^2) ≤ 2*(𝔼 o ∈ centralDisjointOrders b, J o.1 o.2)
  rw [actual_central_residual_second_moment f hf (by omega) (by omega) μ c]
  simp only [expect_add_distrib]
  linarith only [hE,hSplit,hW]

end WindowRanks
