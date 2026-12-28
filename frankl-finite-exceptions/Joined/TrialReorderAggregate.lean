module

public import Joined.TrialDisjointProduct

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_reorder_aggregate {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (O : Finset Ω) (ho : O.Nonempty)
    (σ : Ω → Equiv.Perm α) (ρ : Ω → Equiv.Perm β)
    (F : Equiv.Perm α → Equiv.Perm β → ℝ) :
    (𝔼 p : Equiv.Perm α × Equiv.Perm β, 𝔼 w ∈ O, F (p.1 * σ w) (p.2 * ρ w)) =
      𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, F π τ := by
  rw [expect_comm,← expect_const ho (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, F π τ)]
  refine expect_congr rfl fun w _ => ?_
  rw [← univ_product_univ,expect_product]
  exact Fintype.expect_equiv (Equiv.mulRight (σ w)) _ _ fun π =>
    Fintype.expect_equiv (Equiv.mulRight (ρ w)) _ _ fun τ => rfl

end Window.Pairs
