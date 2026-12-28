module

public import Joined.PairRoundingExperiment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Conditional on the matching, the swap choices, and the private
coin, the original pair of orders is uniform. -/
theorem pair_rounding_outcome_conditional {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (p : ℝ)
    (G : ChainOrders b → ChainOrders b → ChainOrders b → Fin f.count → ℝ) :
    let A := ChainOrders b
    let W (π σ : A) := matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      G x.1 x.2.1 x.2.2.1 x.2.2.2) =
      𝔼 π : A, ∑ σ : A, ∑ u, W π σ*f.weight u*(𝔼 o : A, G o π σ u) := by
  classical
  intro A W
  let n := (Fintype.card A : ℝ)
  let h (o π σ : A) (u : Fin f.count) := (f.weight u/n/n*W π σ)*G o π σ u
  change (∑ x : A × A × A × Fin f.count, h x.1 x.2.1 x.2.2.1 x.2.2.2) = _
  rw [Fintype.sum_prod_type (α₁ := A) (α₂ := A × A × Fin f.count)]
  simp only [Fintype.sum_prod_type (α₁ := A) (α₂ := A × Fin f.count),
    Fintype.sum_prod_type (α₁ := A) (α₂ := Fin f.count)]
  rw [sum_comm,expect_eq_sum_div_card]
  change (∑ π : A, ∑ o : A, ∑ σ : A, ∑ u, h o π σ u) = _ / n
  rw [sum_div]
  apply sum_congr rfl
  intro π _
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro u _
  rw [expect_eq_sum_div_card,← mul_sum]
  change (f.weight u/n/n*W π σ)*(∑ o : A,G o π σ u) =
    W π σ*f.weight u*((∑ o : A,G o π σ u)/n)/n
  ring

/-- An upper bound uniform in the conditional experiment also bounds
the whole coupled experiment. -/
theorem pair_rounding_outcome_conditional_le {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (G : ChainOrders b → ChainOrders b → ChainOrders b → Fin f.count → ℝ)
    (C : ℝ) (h : ∀ π σ u, (𝔼 o : ChainOrders b, G o π σ u) ≤ C) :
    (∑ x : PairRoundingOutcome b f.count, pairRoundingOutcomeWeight f p x*
      G x.1 x.2.1 x.2.2.1 x.2.2.2) ≤ C := by
  classical
  rw [pair_rounding_outcome_conditional]
  let A := ChainOrders b
  let W (π σ : A) := matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2
  have hW (π : A) : ∑ σ, W π σ = 1 := by
    unfold W
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,(matching_label_weight_probability p hp π.2).2,mul_one,
      (matching_label_weight_probability p hp π.1).2]
  have hW₀ (π σ : A) : 0 ≤ W π σ :=
    mul_nonneg ((matching_label_weight_probability p hp π.1).1 σ.1)
      ((matching_label_weight_probability p hp π.2).1 σ.2)
  change (𝔼 π : A, ∑ σ : A, ∑ u, W π σ*f.weight u*(𝔼 o : A, G o π σ u)) ≤ C
  refine (expect_le_expect (fun π _ => sum_le_sum fun σ _ => sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (h π σ u) (mul_nonneg (hW₀ π σ) (hf.1 u)))).trans_eq ?_
  have hSum (π σ : A) : (∑ u, W π σ*f.weight u*C) = W π σ*C := by
    simp only [mul_assoc,← sum_mul,hf.2.1,one_mul,← mul_sum]
  have hTot (π : A) : (∑ σ : A, ∑ u, W π σ*f.weight u*C) = C := by
    simp only [hSum,← sum_mul,hW,one_mul]
  rw [show (fun π : A => ∑ σ : A, ∑ u, W π σ*f.weight u*C) = fun _ => C from funext hTot,
    expect_const univ_nonempty]

end WindowRanks
