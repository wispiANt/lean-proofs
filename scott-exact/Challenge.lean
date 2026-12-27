module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Basic.Real.Basic

public section

/-- Scott, Conjecture 4.4, finite-exception version for fixed rank at least four. -/
theorem Scott.exact_bipartition (r : ℕ) (hr : 4 ≤ r) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      M ≤ H.card → (∀ e ∈ H, e.card = r) →
      ∃ A : Finset V,
        ((H.filter (· ⊆ A)).card : ℝ) ≤ H.card / (2 : ℝ)^r ∧
        ((H.filter (· ⊆ Aᶜ)).card : ℝ) ≤ H.card / (2 : ℝ)^r := by
  sorry
