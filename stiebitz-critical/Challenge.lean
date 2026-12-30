module

public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

namespace Stiebitz

def Paint {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ c : V → Fin q, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def PairOf {V : Type} (a b x y : V) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Cut {V : Type} (G : SimpleGraph V) (q : ℕ) (a b : V) : Prop :=
  ∃ c : V → Fin q, ∀ ⦃x y⦄, G.Adj x y → c x = c y → PairOf a b x y

/-- For k ≥ 2, chromatic number k with both vertex and edge criticality.
A deleted vertex has an unused, arbitrary value in the coloring function. -/
def IsChromaticCritical {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  Paint G k ∧ ¬ Paint G (k - 1) ∧
  (∀ a, ∃ c : V → Fin (k - 1), ∀ ⦃x y⦄, G.Adj x y → c x = c y → x = a ∨ y = a) ∧
  ∀ a b, G.Adj a b → Cut G (k - 1) a b

theorem linear_host :
    ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ, 0 < n → ∀ H : SimpleGraph (Fin n),
      (∃ m : ℕ, ∃ G : SimpleGraph (Fin m), IsChromaticCritical G k ∧
        ∃ f : Fin n ↪ Fin m, ∀ u v, H.Adj u v → G.Adj (f u) (f v)) →
      ∃ m : ℕ, m ≤ (5 * (k - 1) + 18) * n ∧
        ∃ G : SimpleGraph (Fin m), IsChromaticCritical G k ∧
          ∃ f : Fin n ↪ Fin m, ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v) := by
  sorry

end Stiebitz
