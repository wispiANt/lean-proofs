module

public import FK.Bound
public import EMC.Induction

@[expose] public section

open Finset UniformEMC
namespace FK

def ShiftedUpper (n k b : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), Shifted F → (∀ X ∈ F, X.card = k) → EMC.NoThree F →
    (∃ X ∈ F, Disjoint X (block n 2)) → F.card ≤ b

end FK
