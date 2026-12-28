module

public import Joined.Tree.ProductSlotLikelihood
public import Joined.Tree.RepartitionFreshOrder

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

/-- In a whole chain the test can remember the complete order of
all exposed cells. Averaging the marked slots in the unexposed
cell yields the same likelihood for every test of that chain. -/
theorem designated_chain_cell_likelihood {m : ℕ} (A M : Row m)
    (hM : M ⊆ Aᶜ) (w : Fin m → ℝ) (f : Equiv.Perm (Fin m) → ℝ)
    (hf : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ A, ρ x = x) → f (π*ρ) = f π) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Q (U : Row m) := smean U M.card (fun X => ∏ x ∈ X,w x)
    (𝔼 π : Equiv.Perm (Fin m), W π*f π) =
      𝔼 π : Equiv.Perm (Fin m), Q (π • Aᶜ)*f π := by
  intro W Q
  have he := private_fresh_order_disintegration A M (mem_powersetCard.mpr ⟨hM,rfl⟩)
    (fun π X => (∏ x ∈ X,w x)*f π) (fun π ρ hρ X => by rw [hf π ρ hρ])
  simpa only [W,Q,smean,← expect_mul] using he

/-- Exact normalized chain likelihood, including both the fixed
inner order and its uniform latent marking. The normalizer is
a finite mean over the true hidden cell size. -/
theorem designated_chain_likelihood_normalized {m : ℕ} (A M : Row m)
    (hM : M ⊆ Aᶜ) (w : Fin m → ℝ) (f : Equiv.Perm (Fin m) → ℝ)
    (hf : ∀ π ρ : Equiv.Perm (Fin m), (∀ x ∈ A, ρ x = x) → f (π*ρ) = f π) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Q (U : Row m) := smean U M.card (fun X => ∏ x ∈ X,w x)
    let Z := smean univ (Aᶜ.card) Q
    (𝔼 π : Equiv.Perm (Fin m), W π*f π)/(𝔼 π, W π) =
      𝔼 π : Equiv.Perm (Fin m), (Q (π • Aᶜ)/Z)*f π := by
  intro W Q Z
  have hnorm := designated_chain_cell_likelihood A M hM w (fun _ => 1) (by intros; rfl)
  simp only [mul_one] at hnorm
  have hA : Aᶜ ∈ slice m Aᶜ.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have hz : (𝔼 π, W π) = Z := hnorm.trans (uniform_permuted_row hA Q)
  have hmean := designated_chain_cell_likelihood A M hM w f hf
  change (𝔼 π, W π*f π) = (𝔼 π : Equiv.Perm (Fin m), Q (π • Aᶜ)*f π) at hmean
  rw [hz,hmean,expect_div]
  exact expect_congr rfl fun π _ => by ring

end WindowTree
