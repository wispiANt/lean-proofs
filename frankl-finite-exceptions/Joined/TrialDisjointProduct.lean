module

public import Joined.TrialJointOrder

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

theorem trial_disjoint_product_order {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (h' : Disjoint B D)
    (F : Finset α → Finset α → Finset β → Finset β → ℝ) :
    (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, F (A.map π.toEmbedding)
      (C.map π.toEmbedding) (B.map τ.toEmbedding) (D.map τ.toEmbedding)) =
    𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 Y ∈ powersetCard C.card (univ \ X),
      𝔼 U ∈ powersetCard B.card (univ : Finset β), 𝔼 V ∈ powersetCard D.card (univ \ U),
        F X Y U V := by
  rw [trial_disjoint_order A C h (fun X Y =>
    𝔼 τ : Equiv.Perm β, F X Y (B.map τ.toEmbedding) (D.map τ.toEmbedding))]
  exact expect_congr rfl fun X _ => expect_congr rfl fun Y _ => trial_disjoint_order B D h' (F X Y)

end Window.Pairs
