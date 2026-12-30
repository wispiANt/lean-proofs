module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Dynamics.PeriodicPts.Lemmas

public section

/-- Henning and Yeo, Total Domination in Graphs, Conjecture 18.16, p. 155. -/
theorem henningYeo_18_16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (h3 : G.IsRegularOfDegree 3) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧
      (∀ v, ∃ w ∈ S, G.Adj v w) ∧
      ∀ v, v ∉ S → ∃ w, w ∉ S ∧ G.Adj v w := by
  sorry
