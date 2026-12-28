module

public import Joined.CentralAggregateMoments
public import Joined.CentralPairMarginalLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem central_pair_mean_sub {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F G : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    centralPairMean f (fun o u v => F o u v-G o u v) =
      centralPairMean f F-centralPairMean f G := by
  unfold centralPairMean
  change (𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*(F o u v-G o u v)) =
    (𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*F o u v)-
      (𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*G o u v)
  simp only [mul_sub,sum_sub_distrib,expect_sub_distrib]

theorem central_pair_mean_swap {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    centralPairMean f F = centralPairMean f (fun o u v => F o.swap v u) := by
  unfold centralPairMean
  let Q (p q : ChainOrders b) := ∑ u, ∑ v, f.weight u*f.weight v*F (p,q) u v
  change (𝔼 o ∈ centralDisjointOrders b, Q o.1 o.2) =
    𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*F (o.2,o.1) v u
  rw [central_pair_swap_mean Q]
  exact expect_congr rfl fun o _ => by
    unfold Q
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [mul_comm (f.weight u)]

theorem central_pair_mean_first {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → Fin f.count → ℝ) :
    centralPairMean f (fun o u _ => F o.1 u) = f.average F := by
  unfold centralPairMean
  change (𝔼 o ∈ centralDisjointOrders b, ∑ u, ∑ v, f.weight u*f.weight v*F o.1 u) = _
  have h (p : ChainOrders b) :
      (∑ u, ∑ v, f.weight u*f.weight v*F p u) = ∑ u, f.weight u*F p u := by
    apply sum_congr rfl
    intro u _
    rw [show (∑ v, f.weight u*f.weight v*F p u) =
        ∑ v, (f.weight u*F p u)*f.weight v by
      exact sum_congr rfl fun v _ => by ring,← mul_sum,hf.2.1,mul_one]
  simp only [h]
  rw [central_pair_first_order_marginal hm hI hO (fun p => ∑ u, f.weight u*F p u)]
  exact expect_eq_sum_div_card _ _

theorem central_aggregate_mean_swap {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (o : ChainOrders b × ChainOrders b) :
    centralAggregateMean f o.swap = centralAggregateMean f o := by
  simp only [centralAggregateMean,Prod.fst_swap,Prod.snd_swap,union_comm
    ((chainOfOrders o.2).row 0) ((chainOfOrders o.1).row 0)]

end WindowRanks
