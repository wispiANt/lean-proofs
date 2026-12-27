module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ShanLinear

variable {V : Type}

/-- Each distinct pair of edges meets in exactly one vertex. -/
def LinearIntersecting [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card = 1

def Transversal (H : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ e ∈ H, ∃ v ∈ T, v ∈ e

/-- A negative answer to the inequality in Shan, Problem 8.3. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = 29028692 ∧ H.card = 94249 ∧
      (∀ e ∈ H, e.card = 5544) ∧ LinearIntersecting H ∧
      ∀ T : Finset V, Transversal H T →
        5273 ≤ T.card ∧ Fintype.card V + H.card < (5544 + 1) * T.card := by
  sorry

end ShanLinear
