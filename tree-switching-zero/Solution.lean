module

public import TreeSwitchZero.Integration
public import TreeSwitchZero.BatchTail
public import TreeSwitchZero.OrderNineteen
public import TreeSwitchZero.Twenty
public import TreeSwitchZero.SieveFinal

@[expose] public section


/-! The tree clause of Akbari, Kumar, Mohar and Pragada, Problem 1.6.
One diagonal switching makes each distinct adjacency eigenvalue main. -/
namespace TreeSwitchZero
open Matrix CensusCheck Enumeration

theorem all_covered : Covers representatives :=
  covers_of_last order19 order20 finish22

theorem all_main {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ n) :
    let A := G.adjMatrix ℝ
    ∃ s : Fin n → ℤˣ,
      let D := diagonal (fun i => ((s i : ℤ) : ℝ))
      let B := D * A * D
      ∀ l ∈ B.charpoly.roots, ∃ x : Fin n → ℝ, B.mulVec x = l • x ∧ ∑ i, x i ≠ 0 := by
  exact tree_of_reductions all_covered G ht hn


end TreeSwitchZero
