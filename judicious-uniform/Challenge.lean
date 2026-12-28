module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
@[expose] public section

namespace AllColours

/-- Bollobás–Scott (2002), §3 (14), uniform in the finite vertex type. -/
def Goal : Prop :=
  ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (E : Finset (Finset X)),
      M ≤ E.card → (∀ e ∈ E, e.card = r) →
      ∃ χ : X → Fin k, ∀ j : Fin k,
        ((E.filter (fun e => ∀ v ∈ e, χ v = j)).card : ℝ) ≤
          (E.card : ℝ) / (k : ℝ)^r + ε * E.card

theorem bollobas_scott : Goal := by
  sorry

end AllColours
