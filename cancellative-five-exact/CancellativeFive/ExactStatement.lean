module

public import CancellativeFive.Foundation

@[expose] public section

namespace CancellativeFive

/-- The canonical five parts, including empty parts for small orders. -/
abbrev Parts (n : ℕ) (i : Fin 5) := Fin ((n + i.val) / 5)

/-- All transversals, transported by a single relabelling of the vertices. -/
def BalancedFamily {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∃ g : (Σ i : Fin 5, Parts n i) ≃ Fin n,
    H = Finset.univ.image (fun f : (i : Fin 5) → Parts n i =>
      Finset.univ.image (fun i => g ⟨i, f i⟩))

def ExactFive : Prop :=
  ∀ n : ℕ, ex₅ n = P n ∧
    ∀ H : Finset (Finset (Fin n)), Valid H →
      H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H)

end CancellativeFive
