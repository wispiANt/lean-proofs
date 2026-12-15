module

public import SquareDifference

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is in `SquareDifference.Main`.
-/

namespace Alweiss

/-- **Conjecture 6.4.** For all `k` and `g` there is a finite set `X ⊆ ℤ` whose induced subgraph
of the square-difference graph has chromatic number greater than `k` and girth greater than `g`. -/
theorem conjecture_6_4 (k g : ℕ) :
    ∃ X : Finset ℤ,
      (k : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).chromaticNumber ∧
      (g : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).egirth :=
  exists_induced_large_chromatic_girth k g

end Alweiss
