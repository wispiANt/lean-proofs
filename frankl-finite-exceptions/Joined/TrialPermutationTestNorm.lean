module

public import Joined.TrialSplitDrift
public import Joined.TrialUniformOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Either row of a fixed two-part pair under the same relabeling has
its own uniform product-slice marginal. This does not require the two
rows to be disjoint. -/
theorem trial_permuted_product_slice {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
    (f : Finset α → Finset β → ℝ) :
    (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, f (X.map π.toEmbedding) (Y.map τ.toEmbedding)) =
      𝔼 U ∈ powersetCard X.card (univ : Finset α),
        𝔼 V ∈ powersetCard Y.card (univ : Finset β), f U V := by
  calc
    _ = 𝔼 π : Equiv.Perm α, 𝔼 V ∈ powersetCard Y.card (univ : Finset β),
      f (X.map π.toEmbedding) V :=
      expect_congr rfl fun π _ => trial_permutation_slice Y (f (X.map π.toEmbedding))
    _ = _ := trial_permutation_slice X (fun U => 𝔼 V ∈ powersetCard Y.card (univ : Finset β), f U V)

/-- The product of two signed tests along a joint two-part order has
L¹ norm at most the product of their individual slice L² norms. -/
theorem trial_permuted_pair_product_L1 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (f g : Finset α → Finset β → ℝ) (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 U ∈ powersetCard B.card (univ : Finset β), f X U ^ 2) ≤ R ^ 2)
    (hg : (𝔼 Y ∈ powersetCard C.card (univ : Finset α),
      𝔼 V ∈ powersetCard D.card (univ : Finset β), g Y V ^ 2) ≤ S ^ 2) :
    (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      |f (A.map π.toEmbedding) (B.map τ.toEmbedding) *
        g (C.map π.toEmbedding) (D.map τ.toEmbedding)|) ≤ R * S := by
  let F (π : Equiv.Perm α) (τ : Equiv.Perm β) := f (A.map π.toEmbedding) (B.map τ.toEmbedding)
  let G (π : Equiv.Perm α) (τ : Equiv.Perm β) := g (C.map π.toEmbedding) (D.map τ.toEmbedding)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hR hS)
  rw [mul_pow]
  simp only [abs_mul]
  have h := trial_nested_expect_cauchy (univ : Finset (Equiv.Perm α))
    (fun _ => (univ : Finset (Equiv.Perm β))) (fun π τ => |F π τ|) (fun π τ => |G π τ|)
  simp only [sq_abs] at h
  have hF : (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, F π τ ^ 2) ≤ R ^ 2 := by
    exact (trial_permuted_product_slice A B (fun X U => f X U ^ 2)).trans_le hf
  have hG : (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β, G π τ ^ 2) ≤ S ^ 2 := by
    exact (trial_permuted_product_slice C D (fun Y V => g Y V ^ 2)).trans_le hg
  exact h.trans (mul_le_mul hF hG (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end Window.Pairs
