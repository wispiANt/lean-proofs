module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Basic.Real.Basic

@[expose] public section


/-! Akbari, Kumar, Mohar and Pragada, arXiv:2609.27046v1, Problem 1.6,
tree clause. The lower bound excludes K₂. One switching serves all distinct roots. -/

namespace TreeSwitchZero

open Matrix

theorem all_main {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ n) :
    let A := G.adjMatrix ℝ
    ∃ s : Fin n → ℤˣ,
      let D := diagonal (fun i => ((s i : ℤ) : ℝ))
      let B := D * A * D
      ∀ l ∈ B.charpoly.roots, ∃ x : Fin n → ℝ, B.mulVec x = l • x ∧ ∑ i, x i ≠ 0 := by
  sorry

end TreeSwitchZero
