module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/- Partial target for the tree part of Akbari et al., Problem 1.6. -/
@[expose] public section
namespace TreeSwitch

def Hits {V : Type*} [Fintype V] (A : Matrix V V ℝ) (s : V → ℤˣ) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, A.mulVec x = lam • x ∧ (∑ v, ((s v : ℤ) : ℝ) * x v) ≠ 0

noncomputable def missed {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (s : V → ℤˣ) : Multiset ℝ := by
  classical
  exact A.charpoly.roots.filter (fun lam => ¬ Hits A s lam)

/-- The exceptional set and bound are chosen before the tree.
    A single signing witnesses both clauses. -/
def BoundedMissedMultiplicity : Prop :=
  ∃ (F : Finset ℝ) (C : ℕ), ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsTree → ∃ s : Fin n → ℤˣ,
      (∀ lam ∈ missed (G.adjMatrix ℝ) s, lam ∈ F) ∧
      (missed (G.adjMatrix ℝ) s).card ≤ C

end TreeSwitch

/-- Partial answer to the tree part of Problem 1.6. -/
theorem TreeSwitch.bounded_missed_multiplicity : TreeSwitch.BoundedMissedMultiplicity := by
  sorry
