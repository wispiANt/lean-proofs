module

public import RotDist

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proof is
`RotDist.Graph.diameter_eq` in `RotDist/Graph.lean`.
-/

namespace RotDist

theorem rotation_graph_diameter (n : ℕ) (hn : 11 ≤ n) :
    (rotationGraph n).ediam = ((2 * n - 6 : ℕ) : ℕ∞) :=
  Graph.diameter_eq n hn

end RotDist
