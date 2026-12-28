module

public import Joined.PairRoundingConditioning

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Expectation of a quantity independent of the private coin,
expanded over the two matching and order coordinates. -/
theorem pair_rounding_product_law {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (p : ℝ)
    (G : ChainOrders b → ChainOrders b → ChainOrders b → ℝ) :
    let A := Equiv.Perm (Fin b.m)
    let B := Equiv.Perm (Fin b.N)
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      G x.1 x.2.1 x.2.2.1) =
    𝔼 π : A, 𝔼 ρ : B, ∑ σ : A, ∑ τ : B,
      matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*
        (𝔼 o : A, 𝔼 q : B, G (o,q) (π,ρ) (σ,τ)) := by
  classical
  intro A B
  rw [pair_rounding_outcome_conditional f p (fun o π σ _ => G o π σ)]
  have hPoint (π σ : ChainOrders b) :
      (∑ u, (matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2)*f.weight u*
        (𝔼 o : ChainOrders b, G o π σ)) =
      (matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2)*
        (𝔼 o : ChainOrders b, G o π σ) := by
    rw [← sum_mul,← mul_sum,hf.2.1,mul_one]
  simp only [hPoint,Fintype.sum_prod_type (α₁ := A) (α₂ := B),Prod.fst,Prod.snd]
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro π _
  apply expect_congr rfl
  intro ρ _
  rw [sum_product]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  rw [expect_product]

/-- Summing one-coordinate contributions over the independent
matching law puts no factor from the other matching into the bound. -/
theorem matching_product_law_add {n m : ℕ} (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ)
    (G : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 ρ : Equiv.Perm (Fin m),
      ∑ σ, ∑ τ, matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(F π σ+G ρ τ)) =
    (𝔼 π : Equiv.Perm (Fin n), ∑ σ, matchingLabelWeight p π σ*F π σ)+
      (𝔼 ρ : Equiv.Perm (Fin m), ∑ τ, matchingLabelWeight p ρ τ*G ρ τ) := by
  classical
  have h (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)) :
      (∑ σ, ∑ τ, matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(F π σ+G ρ τ)) =
      (∑ σ, matchingLabelWeight p π σ*F π σ)+(∑ τ, matchingLabelWeight p ρ τ*G ρ τ) := by
    have hOne (σ : Equiv.Perm (Fin n)) :
        (∑ τ, matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(F π σ+G ρ τ)) =
          matchingLabelWeight p π σ*F π σ+
          (∑ τ, matchingLabelWeight p ρ τ*G ρ τ)*matchingLabelWeight p π σ := by
      have hP (τ : Equiv.Perm (Fin m)) :
          matchingLabelWeight p π σ*matchingLabelWeight p ρ τ*(F π σ+G ρ τ) =
          (matchingLabelWeight p π σ*F π σ)*matchingLabelWeight p ρ τ+
            (matchingLabelWeight p ρ τ*G ρ τ)*matchingLabelWeight p π σ := by ring
      simp only [hP,sum_add_distrib,← sum_mul,← mul_sum,
        (matching_label_weight_probability p hp ρ).2,mul_one]
    simp only [hOne,sum_add_distrib,← mul_sum,(matching_label_weight_probability p hp π).2,mul_one]
  simp only [h,expect_add_distrib,expect_const univ_nonempty]

end WindowRanks
