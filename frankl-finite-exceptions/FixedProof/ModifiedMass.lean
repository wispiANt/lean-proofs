module

public import Joined.Last.Avg

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- For Lemma 44 the modified layer mass can only decrease when a member is
removed. Added members do not use any of the original mass budget. -/
theorem modified_layer_mass {ι : Type*} {n m : ℕ} (ranks : Finset ι)
    (W baseline : ι → ℝ) (original modified : ι → Equiv.Perm (Fin n) → Prop)
    [DecidableRel original] [DecidableRel modified] {M U : ℝ}
    (hW : ∀ j ∈ ranks, 0 ≤ W j)
    (originalMass : -U ≤ ∑ j ∈ ranks, W j *
      (avg n m (fun σ => if original j σ then 1 else 0) - baseline j))
    (removedMass : (∑ j ∈ ranks, W j *
      avg n m (fun σ => if original j σ ∧ ¬ modified j σ then 1 else 0)) ≤ M) :
    -U - M ≤ ∑ j ∈ ranks, W j *
      (avg n m (fun σ => if modified j σ then 1 else 0) - baseline j) := by
  have oneLayer : ∀ j ∈ ranks, W j *
      (avg n m (fun σ => if original j σ then 1 else 0) - baseline j) -
        W j * avg n m (fun σ => if original j σ ∧ ¬ modified j σ then 1 else 0) ≤
      W j * (avg n m (fun σ => if modified j σ then 1 else 0) - baseline j) := by
    intro j hj
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hW j hj)
    rw [sub_right_comm, ← avg_sub]
    apply sub_le_sub_right
    apply avg_mono
    intro σ _
    by_cases ho : original j σ <;> by_cases hm : modified j σ <;> simp [ho, hm]
  have hs := sum_le_sum oneLayer
  rw [sum_sub_distrib] at hs
  linarith only [originalMass, removedMass, hs]

end Last
