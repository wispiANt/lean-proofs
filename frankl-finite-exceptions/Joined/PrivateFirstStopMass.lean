module

public import Joined.ClippedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The rank test averaged over its private variables, at a fixed row. -/
noncomputable def private_rank_mean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (i : ℤ) (X : Row a.n) : ℝ :=
  ∑ u, f.weight u*(if f.test u i X then 1 else 0)

/-- The first-stop mass along the actual order equals the difference of
the two adjacent passing probabilities, including the artificial bottom
and the test above the clip. -/
theorem private_cutoff_first_stop_mass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b)
    (i : ℤ) (hi : -(M : ℤ) ≤ i) :
    (∑ u, f.weight u*(if f.cutoff o u = i then (1 : ℝ) else 0)) =
    private_rank_mean f i ((chainOfOrders o).row i) -
      private_rank_mean f (i+1) ((chainOfOrders o).row (i+1)) := by
  classical
  unfold private_rank_mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  have hS (j : ℤ) (hj : -(M : ℤ) ≤ j) :
      j ≤ f.cutoff o u ↔ f.test u j ((chainOfOrders o).row j) = true := by
    by_cases hj' : -(M : ℤ) < j
    · exact clipped_chain_survival f hf o u j hj'
    · have he : j = -(M : ℤ) := by omega
      have hTests := hf.2.2 u
      rcases hTests with ⟨_,_,_,_,_,_,hL,_,_,hBottom,_,_⟩
      rw [he]
      refine iff_of_true (clippedCutoff_bounds _ _ hL _).1 ?_
      specialize hBottom ((chainOfOrders o).row (-(M : ℤ)))
      by_contra hn
      simp [hn] at hBottom
  simp only [← mul_sub,← hS i hi,← hS (i+1) (by omega : -(M : ℤ) ≤ i+1)]
  congr 1
  split_ifs <;> norm_num <;> omega

end WindowRanks
