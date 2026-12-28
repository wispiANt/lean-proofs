module

public import Joined.BoundedConditionalCorrelation
public import Joined.CentralAggregateFieldComparison
public import Joined.CentralCutoffConditionalNorm
public import Joined.CentralPairCorrelationFactor
public import Joined.CentralPairMoments
public import Joined.CentralPartnerFieldComparison
public import Joined.PairCentralSelfMoment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

private theorem central_rank_pair_row {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (o : ChainOrders b) :
    (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
  rw [chain_row_as_rank_pair hm]
  simp

private theorem central_aggregate_mean_coordinates {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hm : b.m ≤ a.n)
    (p q : ChainOrders b) :
    centralAggregateMean f (p,q) = centralAggregateCoordinates f hm
      (orderedPrefix p.1 b.K) (orderedPrefix p.2 b.g)
      (orderedPrefix q.1 b.K) (orderedPrefix q.2 b.g) := by
  have hUnion : rankPairRow b hm
      (orderedPrefix p.1 b.K ∪ orderedPrefix q.1 b.K,
        orderedPrefix p.2 b.g ∪ orderedPrefix q.2 b.g) =
      (chainOfOrders p).row 0 ∪ (chainOfOrders q).row 0 := by
    rw [central_rank_pair_row hm p,central_rank_pair_row hm q]
    simp only [rankPairRow,Prod.fst,Prod.snd,map_union]
    ac_rfl
  unfold centralAggregateMean centralAggregateCoordinates
  simp only [hUnion]
  exact sum_congr rfl fun z _ => (expect_eq_sum_div_card _ _).symm

/-- The central conditional field approximation controls the cross
moment of the actual pair, with the actual first row supplying the
cutoff factor. -/
theorem pair_central_conditional_cross_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hK₀ : K₀ ≤ min b.K b.g)
      (hSize : b.K+b.g = a.d) (hL : L ≤ (M : ℤ)),
    |centralPairMean f (fun o u v => (f.cutoff o.1 u : ℝ)*
        (centralAggregateMean f o-(f.cutoff o.2 v : ℝ)-
          pairProjectionFieldValue f ((chainOfOrders o.1).row 0)))| ≤
      C*(M : ℝ)^3/min b.K b.g := by
  obtain ⟨K₀,C,hC,H⟩ := central_partner_field_comparison
  let c := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
  have hc : 0 ≤ c := tsum_nonneg fun _ => by positivity
  refine ⟨K₀,24*c+2*C,by positivity,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ hSize hL
  let U₀ (o : ChainOrders b) := orderedPrefix o.1 b.K
  let V₀ (o : ChainOrders b) := orderedPrefix o.2 b.g
  let B₀ (U : Row b.m) (V : Row b.N) := pairProjectionFieldValue f (rankPairRow b hm (U,V))
  let R (U : Row b.m) (V : Row b.N) (X : Row b.m) (Y : Row b.N) :=
    centralAggregateCoordinates f hm U V X Y
  let A (U : Row b.m) (V : Row b.N) :=
    𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g, R U V X Y
  let C₀ (U : Row b.m) (V : Row b.N) :=
    ∑ z ∈ Ioc (-2*(M : ℤ)) (2*(M : ℤ)),
      ((pairContainingField f z).value b (rankPairRow b hm (U,V))-(pairContainingField f z).center)
  let Q₀ (U : Row b.m) (V : Row b.N) :=
    ∑ j ∈ Ioc (-(M : ℤ)) (M : ℤ),
      ((pairAvoidingField f j).value b (rankPairRow b hm (U,V))-(pairAvoidingField f j).center)
  let μ (U : Row b.m) (V : Row b.N) :=
    𝔼 p ∈ centralOrderFiber b U V, ∑ u, f.weight u*(f.cutoff p u : ℝ)
  let P := centralPartnerCutoffMean f
  have h₁ : Real.sqrt (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, (A U V-C₀ U V)^2) ≤
      24*c*(M : ℝ)^2/min b.K b.g :=
    central_aggregate_field_comparison f hf hm hKM hgM hKi hgi hSize hL
  have h₂ : Real.sqrt (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, (P U V-Q₀ U V)^2) ≤
      2*C*(M : ℝ)^2/min b.K b.g := H f hf hm hKM hgM hKi hgi hK₀
  have h₃ := bounded_conditional_correlation (slice b.m b.K) (slice b.N b.g) μ
    (fun U V => A U V-C₀ U V) (fun U V => P U V-Q₀ U V) M (by positivity)
    (fun U _ V _ => private_cutoff_conditional_abs_bound f hf (centralOrderFiber b U V))
  have hFact := central_pair_first_correlation_factor f hf hm (by omega) (by omega)
    (fun o u => (f.cutoff o u : ℝ)) (fun o u => (f.cutoff o u : ℝ))
    (fun U V X Y => R U V X Y-B₀ U V)
  have hLHS : (fun (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) =>
      (f.cutoff o.1 u : ℝ)*(centralAggregateMean f o-(f.cutoff o.2 v : ℝ)-
        pairProjectionFieldValue f ((chainOfOrders o.1).row 0))) =
    (fun o u v => (f.cutoff o.1 u : ℝ)*(R (U₀ o.1) (V₀ o.1) (U₀ o.2) (V₀ o.2)-
      B₀ (U₀ o.1) (V₀ o.1)-(f.cutoff o.2 v : ℝ))) := by
    funext o u v
    rw [central_rank_pair_row hm,show centralAggregateMean f o =
      R (U₀ o.1) (V₀ o.1) (U₀ o.2) (V₀ o.2) from central_aggregate_mean_coordinates f hm o.1 o.2]
    unfold B₀ U₀ V₀
    ring
  let ν (X : Row b.m) (Y : Row b.N) :=
    𝔼 q ∈ centralOrderFiber b X Y, ∑ v, f.weight v*(f.cutoff q v : ℝ)
  have hLaw (U : Row b.m) (hU : U ∈ slice b.m b.K) (V : Row b.N) (hV : V ∈ slice b.N b.g) :
      (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        (R U V X Y-B₀ U V-ν X Y)) = (A U V-C₀ U V)-(P U V-Q₀ U V) := by
    have hU' : (Uᶜ.powersetCard b.K).Nonempty := by
      rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
      omega
    have hV' : (Vᶜ.powersetCard b.g).Nonempty := by
      rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hV).2]
      omega
    simp only [expect_sub_distrib,expect_const hU',expect_const hV']
    change A U V-B₀ U V-P U V = _
    change A U V-(C₀ U V-Q₀ U V)-P U V = _
    ring
  rw [hLHS]
  change centralPairMean f _ = (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
    μ U V*(𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
      (R U V X Y-B₀ U V-ν X Y))) at hFact
  rw [hFact,expect_congr rfl (fun U hU => expect_congr rfl (fun V hV => by rw [hLaw U hU V hV]))]
  refine h₃.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans_eq ?_)
  ring

end WindowRanks
