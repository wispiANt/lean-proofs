module

public import Joined.CentralPrivateJointLaw
public import Joined.ClippedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem private_cutoff_survival_at_clip {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b)
    (u : Fin f.count) (i : ℤ) (hi : -(M : ℤ) ≤ i) :
    i ≤ f.cutoff o u ↔ f.test u i ((chainOfOrders o).row i) = true := by
  by_cases h : -(M : ℤ) < i
  · exact clipped_chain_survival f hf o u i h
  · have hI : i = -(M : ℤ) := by omega
    subst i
    have ht := hf.2.2 u
    have hB := ht.2.2.2.2.2.2.2.2.2.1 ((chainOfOrders o).row (-(M : ℤ)))
    change (if f.test u (-(M : ℤ)) ((chainOfOrders o).row (-(M : ℤ))) = true
      then (1 : ℝ) else 0) = 1 at hB
    have hPass : f.test u (-(M : ℤ)) ((chainOfOrders o).row (-(M : ℤ))) = true := by
      by_contra hn
      simp [hn] at hB
    have hCut := (clippedCutoff_bounds (-(M : ℤ)) L ht.2.2.2.2.2.2.1
      (fun j => f.test u j ((chainOfOrders o).row j) = true)).1
    exact iff_of_true hCut hPass

/-- With both ranks in the clip, independent coins factor the joint
survival into the two actual private passing probabilities. -/
theorem private_joint_survival_product {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (i j : ℤ)
    (hi : -(M : ℤ) ≤ i) (hj : -(M : ℤ) ≤ j) (o p : ChainOrders b) :
    (∑ u, ∑ v, f.weight u*f.weight v*
      (if i ≤ f.cutoff o u ∧ j ≤ f.cutoff p v then (1 : ℝ) else 0)) =
    private_rank_mean f i ((chainOfOrders o).row i)*private_rank_mean f j ((chainOfOrders p).row j) := by
  unfold private_rank_mean
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  have hI := private_cutoff_survival_at_clip f hf o u i hi
  have hJ := private_cutoff_survival_at_clip f hf p v j hj
  by_cases hu : f.test u i ((chainOfOrders o).row i) = true <;>
    by_cases hv : f.test v j ((chainOfOrders p).row j) = true <;>
    simp [hu,hv,show (i ≤ f.cutoff o u) ↔ _ from hI,show (j ≤ f.cutoff p v) ↔ _ from hJ]

end WindowRanks
