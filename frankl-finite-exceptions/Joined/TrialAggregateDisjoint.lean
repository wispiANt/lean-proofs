module

public import Joined.TrialReorderAggregate
public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_aggregate_disjoint {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (O : Finset Ω) (ho : O.Nonempty)
    (σ : Ω → Equiv.Perm α) (ρ : Ω → Equiv.Perm β)
    (A C : Finset α) (B D : Finset β) (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : Finset α → Finset β → ℝ) (W : Finset α → Finset α → Finset β → Finset β → ℝ) :
    let R (p : Equiv.Perm α × Equiv.Perm β) (w : Ω) := A.map (p.1 * σ w).toEmbedding
    let T (p : Equiv.Perm α × Equiv.Perm β) (w : Ω) := C.map (p.1 * σ w).toEmbedding
    let U (p : Equiv.Perm α × Equiv.Perm β) (w : Ω) := B.map (p.2 * ρ w).toEmbedding
    let V (p : Equiv.Perm α × Equiv.Perm β) (w : Ω) := D.map (p.2 * ρ w).toEmbedding
    (𝔼 p, 𝔼 w ∈ O, f (R p w) (U p w) * g (T p w) (V p w) *
      W (R p w) (T p w) (U p w) (V p w)) = trialCentral A C B D f g W := by
  intro R T U V
  let F (X Y : Finset α) (Z S : Finset β) := f X Z * g Y S * W X Y Z S
  exact (trial_reorder_aggregate O ho σ ρ (fun π τ => F (A.map π.toEmbedding)
    (C.map π.toEmbedding) (B.map τ.toEmbedding) (D.map τ.toEmbedding))).trans
      (trial_disjoint_product_order A C B D hac hbd F)

end Window.Pairs
