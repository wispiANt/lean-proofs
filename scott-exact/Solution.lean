module

public import ExactLowInput
public import UpperRanks
public import LowerRanks

public section

namespace Scott
open TwoColours

/-- The finite-exception form of Scott's Conjecture 4.4 in every fixed rank at least four. -/
theorem exact_bipartition (r : ℕ) (hr : 4 ≤ r) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      M ≤ H.card → (∀ e ∈ H, e.card = r) →
      ∃ A : Finset V,
        ((H.filter (· ⊆ A)).card : ℝ) ≤ H.card / (2 : ℝ)^r ∧
        ((H.filter (· ⊆ Aᶜ)).card : ℝ) ≤ H.card / (2 : ℝ)^r := by
  have cert : Weighted r := by
    rcases lt_or_ge r 30 with h|h
    · exact weighted_low hr (by omega)
    exact weighted_from_30 h
  obtain ⟨M,hM⟩ := ExactSplit.exact_of_weighted hr cert
  refine ⟨M,?_⟩
  intro V _ _ H hm hu
  obtain ⟨A,ha,hb⟩ := hM V H hm hu
  refine ⟨A,(le_div_iff₀' (by positivity)).mpr ?_,(le_div_iff₀' (by positivity)).mpr ?_⟩
  · exact_mod_cast ha
  · exact_mod_cast hb

end Scott

#print axioms Scott.exact_bipartition
