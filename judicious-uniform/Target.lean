module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace AllColours

def Colour (r k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (E : Finset (Finset X)),
      M ≤ E.card → (∀ e ∈ E, e.card = r) →
      ∃ χ : X → Fin k, ∀ j : Fin k,
        ((E.filter (fun e => ∀ v ∈ e, χ v = j)).card : ℝ) ≤
          (E.card : ℝ) / (k : ℝ)^r + ε * E.card

def Statement : Prop := ∀ r k : ℕ, 1 ≤ r → 1 ≤ k → Colour r k

end AllColours
