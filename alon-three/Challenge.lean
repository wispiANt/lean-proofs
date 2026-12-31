module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Basic.Real.Basic

public section

/-!
# Hitting all maximum independent sets

Noga Alon, Problem 5, Graph Theory, Oberwolfach Report 1/2022, p. 67.
The last quantifier says that every vertex set meeting all independent
sets of maximum cardinality has size at least βn. Both β and the order
threshold are chosen before n.
-/

theorem AlonThree.counterexample (c : ℝ) (hc : c < 1 / 2) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G.chromaticNumber = 3 ∧
        c * n < (G.indepNum : ℝ) ∧
        ∀ P : Finset (Fin n),
          (∀ I : Finset (Fin n), G.IsNIndepSet G.indepNum I → (P ∩ I).Nonempty) →
          β * n ≤ (P.card : ℝ) := by
  sorry
