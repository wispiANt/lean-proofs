module

public import Joined.PairAggregateWindowFeasible
public import Joined.PrivateGroupSquareBound
public import Joined.PrivatePairWeight

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 540000

/-- The aggregate squared moment is at most the squared moment of
the two actual private cutoffs plus the cubic finite-rank error. -/
theorem pair_aggregate_moment_upper :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hLo : -(M : ℤ) ≤ L) (hL : L ≤ (M : ℤ))
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (hSize : b.K+b.g = a.d) (hM : 0 < M),
    (𝔼 o ∈ centralDisjointOrders b, ((centralAggregateMean f o)^2+centralAggregateVariance f o)) ≤
      centralPairMean f (fun o u v => ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2)+
        C*(M : ℝ)^3/min b.K b.g := by
  obtain ⟨K₁,C₁,hC₁,H₁⟩ := private_group_greedy_square_bound
  obtain ⟨K₂,C₂,hC₂,H₂⟩ := private_central_joint_rank_comparison
  refine ⟨max K₁ K₂,C₁+18*C₂,by positivity,?_⟩
  intro a b M L f hf hm hLo hL hKM hgM hKi hgi hK₀ hSize hM
  let D := privateGroupTests f
  let I := Icc (-(M : ℤ)) (M : ℤ)
  let J := I ×ˢ I
  let ψ (x : ℤ) := (x : ℝ)^2
  let W (o : ChainOrders b × ChainOrders b) (u v : Fin f.count) :=
    ((f.cutoff o.1 u : ℝ)+(f.cutoff o.2 v : ℝ))^2
  let p (z : ℤ × ℤ) := groupSurvival D z.1*groupSurvival D z.2
  let d (z : ℤ × ℤ) := groupJoint D D false z.1 z.2
  let e (z : ℤ × ℤ) :=
    𝔼 o ∈ centralDisjointOrders b, private_rank_mean f z.1 ((chainOfOrders o.1).row z.1)*
      private_rank_mean f z.2 ((chainOfOrders o.2).row z.2)
  have hB := actual_aggregate_second_moment_bound f hf hm (by omega) (by omega)
    ⟨by omega,by omega,hSize,hLo,hL⟩
    (fun o ho z hz => central_aggregate_window_feasible hm (by omega) (by omega)
      (by omega) (by omega) hSize hL o ho z hz)
  have hB' : (𝔼 o ∈ centralDisjointOrders b, ((centralAggregateMean f o)^2+
      centralAggregateVariance f o)) ≤ mergedMean D D ψ := by
    rw [private_group_greedy_mean f hf hm ψ]
    have hJ : Ioc (-2*(M : ℤ)) (max 0 (L+L)) =
        Ioc (-((M+M : ℕ) : ℤ)) (max 0 (L+L)) := by
      congr 1
      push_cast
      ring
    dsimp only at hB
    simp only [centralAggregateMean,centralAggregateVariance,aggregateTerm,Window.expectation,← expect_eq_sum_div_card,ψ]
    simpa only [hJ] using hB
  have hInd : independentGroupMean D D ψ = independentPrivatePairMean f W := by
    rw [private_independent_group_mean_eq f hf hm]
    simp only [W,ψ,Int.cast_add]
  have hGreedy := H₁ f hf hm hKM hgM hKi hgi (by omega) hM
  change |mergedMean D D ψ-independentGroupMean D D ψ-
    2*∑ z ∈ Icc D.low D.high ×ˢ Icc D.low D.high, (d z-p z)| ≤ _ at hGreedy
  have hLow : D.low = -(M : ℤ) := by simp [GroupRankTests.low]
  have hHigh : D.high = (M : ℤ) := by simp [GroupRankTests.high]
  rw [hLow,hHigh,hInd] at hGreedy
  have hMoment : centralPairMean f W-independentPrivatePairMean f W =
      2*∑ z ∈ J, (e z-p z) := private_pair_square_survival_difference f hf hm (by omega) (by omega)
  have hCompare (z : ℤ × ℤ) (hz : z ∈ J) : d z-e z ≤ C₂*(M : ℝ)/min b.K b.g := by
    have h := H₂ f hf hm hKM hgM hKi hgi (by omega) z.1 z.2 (mem_product.mp hz).1 (mem_product.mp hz).2
    exact (le_abs_self (d z-e z)).trans ((by rw [abs_sub_comm] : |d z-e z| ≤ |e z-d z|).trans h)
  have hCard : J.card ≤ (3*M)^2 := by
    have hI' : I.card ≤ 3*M := by
      rw [Int.card_Icc]
      omega
    rw [show J = I ×ˢ I from rfl,card_product,sq]
    exact Nat.mul_le_mul hI' hI'
  have hCard' : (J.card : ℝ) ≤ (3*(M : ℝ))^2 := by exact_mod_cast hCard
  have hSum : (∑ z ∈ J, (d z-p z))-(∑ z ∈ J, (e z-p z)) ≤
      9*C₂*(M : ℝ)^3/min b.K b.g := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ J, C₂*(M : ℝ)/min b.K b.g := sum_le_sum fun z hz => by
        convert hCompare z hz using 1 <;> ring
      _ ≤ (3*(M : ℝ))^2*(C₂*(M : ℝ)/min b.K b.g) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hCard' (by positivity)
      _ = _ := by ring
  have hMin : (0 : ℝ) < ((min b.K b.g : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < min b.K b.g by omega)
  have hKB : ((min b.K b.g : ℕ) : ℝ) ≤ b.K := by exact_mod_cast min_le_left b.K b.g
  have hRate := div_le_div_of_nonneg_left (show 0 ≤ C₁*(M : ℝ)^3 by positivity) hMin hKB
  have hGreedy' : mergedMean D D ψ-independentPrivatePairMean f W-2*∑ z ∈ J, (d z-p z) ≤
      C₁*(M : ℝ)^3/b.K := (le_abs_self _).trans hGreedy
  change _ ≤ centralPairMean f W+_
  refine hB'.trans ?_
  have hLast : (C₁+18*C₂)*(M : ℝ)^3/min b.K b.g =
      C₁*(M : ℝ)^3/min b.K b.g+2*(9*C₂*(M : ℝ)^3/min b.K b.g) := by ring
  rw [hLast]
  linarith only [hGreedy',hMoment,hSum,hRate]

end WindowRanks
