module

public import Joined.LastTools.Moments
public import Joined.TrialFixedSum
public import Joined.TrialUniformOrder

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialSliceVar {α : Type*} [Fintype α] (s : ℤ) (c : α → ℝ) : ℝ :=
  let n := (Fintype.card α : ℝ)
  let k := ((trialFront α s).card : ℝ)
  k * (n-k) / (n*(n-1)) * ∑ x, c x ^ 2

private theorem aux {γ : Type*} [Fintype γ] [DecidableEq γ] (f : γ → ℝ) (hf : ∑ x, f x = 0) (i : ℤ) :
      let a (p : Equiv.Perm γ) := ∑ x ∈ (trialFront γ i).map p.toEmbedding, f x
      (𝔼 p, a p) = 0 ∧ (𝔼 p, a p ^ 2) = trialSliceVar i f := by
    intro a
    have hk := card_le_card (subset_univ (trialFront γ i))
    constructor
    · refine (trial_permutation_slice _ (fun X => ∑ x ∈ X, f x)).trans ?_
      simpa only [hf,mul_zero] using! smean_linear hk f
    · refine (trial_permutation_slice _ (fun X => (∑ x ∈ X, f x)^2)).trans ?_
      simpa only [card_univ,trialSliceVar] using! smean_sq hk hf

theorem trial_aggregate_moments {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0) (P : ℝ) (s t : ℤ) :
    let Z := trialAggregateScore c d P s t
    (𝔼 p, Z p) = 0 ∧ (𝔼 p, Z p ^ 2) = (trialSliceVar s c + trialSliceVar t d)/P^2 := by
  intro Z
  obtain ⟨hx,hx'⟩ := aux c hc s
  obtain ⟨hy,hy'⟩ := aux d hd t
  constructor <;> rw [← univ_product_univ,expect_product] <;>
    simp only [Z,trialAggregateScore,trialPartScore,div_pow,add_sq,← expect_div,
      expect_add_distrib,← mul_expect,expect_const univ_nonempty,hx,hy,hx',hy',
      mul_zero,add_zero,zero_add,zero_div]

end Window.Pairs
