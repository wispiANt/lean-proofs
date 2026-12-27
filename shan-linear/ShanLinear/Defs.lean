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

end ShanLinear
