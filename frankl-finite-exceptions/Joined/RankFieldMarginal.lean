module

public import Joined.ChainFirstStopTransition
public import Joined.HiddenFieldCoordinates
public import Joined.PairProjectionFields
public import Joined.PrivateJointSurvival

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The uncontrolled hidden-row mean is the mean over independent
coordinates of the prescribed part sizes. -/
theorem hidden_rows_product_expectation {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (F : HiddenField a) (g : Row a.n → ℝ) :
    (𝔼 X ∈ F.rows b, g X) = 𝔼 U ∈ slice b.m F.insideSize,
      𝔼 V ∈ slice b.N F.outsideSize, g (rankPairRow b hm (U,V)) := by
  have H := expect_equiv (rankPairEquiv b hm)
    (fun Y => (hidden_rows_rank_pair b hm F Y).symm)
    (fun Y _ => rfl) (f := fun Y => g (rankPairRow b hm Y)) (g := g)
  rw [expect_product] at H
  exact H.symm

/-- A hidden avoiding test at rank z has exactly the same marginal
law as the rank-z row of the original private chain. -/
theorem pair_avoiding_rows_expectation {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hm : b.m ≤ a.n) (z : ℤ)
    (hK : ((b.K : ℤ)+z).toNat ≤ b.m) (hg : ((b.g : ℤ)-z).toNat ≤ b.N)
    (g : Row a.n → ℝ) :
    (𝔼 X ∈ (pairAvoidingField f z).rows b, g X) =
      𝔼 q : ChainOrders b, g ((chainOfOrders q).row z) := by
  rw [hidden_rows_product_expectation b hm,← univ_product_univ,expect_product]
  simp only [pairAvoidingField,chain_row_as_rank_pair hm]
  symm
  calc
    _ = 𝔼 p : Equiv.Perm (Fin b.m), 𝔼 V ∈ slice b.N ((b.g : ℤ)-z).toNat,
        g (rankPairRow b hm (orderedPrefix p ((b.K : ℤ)+z).toNat,V)) := by
      exact expect_congr rfl (fun p _ => uniform_order_prefix hg (fun V => g (rankPairRow b hm (orderedPrefix p ((b.K : ℤ)+z).toNat,V))))
    _ = _ := uniform_order_prefix hK (fun U => 𝔼 V ∈ slice b.N ((b.g : ℤ)-z).toNat,
      g (rankPairRow b hm (U,V)))

/-- The avoiding field's linear deviation is the upper or lower
private cutoff probability according to the rank's sign. -/
theorem pair_avoiding_linear_deviation {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (z : ℤ)
    (hz : -(M : ℤ) ≤ z)
    (hK : ((b.K : ℤ)+z).toNat ≤ b.m) (hg : ((b.g : ℤ)-z).toNat ≤ b.N) :
    (𝔼 X ∈ (pairAvoidingField f z).rows b, |private_rank_mean f z X-(if z ≤ 0 then 1 else 0)|) =
      f.average (fun o u => if (if z > 0 then z ≤ f.cutoff o u else f.cutoff o u < z)
        then (1 : ℝ) else 0) := by
  rw [pair_avoiding_rows_expectation f hm z hK hg]
  unfold PrivateRankTests.average
  rw [show ∀ g : ChainOrders b → ℝ, expectation univ g = 𝔼 o, g o from
    fun g => (expect_eq_sum_div_card _ _).symm]
  apply expect_congr rfl
  intro o _
  have hV := private_rank_mean_mem_unit f hf z ((chainOfOrders o).row z)
  have hSur (u : Fin f.count) := private_cutoff_survival_at_clip f hf o u z hz
  by_cases hp : 0 < z
  · simp only [not_le.mpr hp,if_false,if_pos hp,sub_zero]
    rw [abs_of_nonneg hV.1]
    simp only [private_rank_mean,hSur]
  · simp only [not_lt.mp hp,if_true,if_neg hp]
    rw [abs_of_nonpos (sub_nonpos.mpr hV.2),neg_sub]
    unfold private_rank_mean
    conv_lhs => rw [← hf.2.1,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    have Heq := hSur u
    by_cases hu : z ≤ f.cutoff o u
    · rw [if_pos (Heq.mp hu),if_neg (not_lt_of_ge hu)]
      simp [hf.2.1]
    · rw [if_neg (mt Heq.mpr hu),if_pos (lt_of_not_ge hu)]
      simp [hf.2.1]

end WindowRanks
