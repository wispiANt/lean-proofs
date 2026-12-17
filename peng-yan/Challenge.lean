module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

public section

/- The definitions below reproduce the statement vocabulary of Google DeepMind's
formalization of Cheng, Huang, Liu, Wang and Yan, arXiv:2602.23801v1, and
its edge-colouring library. See README.md for attribution and licenses. -/
open SimpleGraph

section
variable {V W α β : Type*}
variable {G : SimpleGraph V}

/-- Distinct edges sharing a vertex have different colours. -/
def SimpleGraph.IsProperEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

end
section
variable {V α : Type*} {G : SimpleGraph V}

def SimpleGraph.Walk.edgeList {u v : V} (p : G.Walk u v) : List G.edgeSet :=
  p.darts.map fun d ↦ ⟨d.edge, d.edge_mem⟩

namespace Papers.arxiv_2602_23801

def walkColorSet {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) : Set α :=
  {c | ∃ e ∈ p.edgeList, χ e = c}

noncomputable def walkColorCount {u v : V} (p : G.Walk u v) (χ : G.EdgeLabeling α) : ℕ :=
  (walkColorSet p χ).ncard

def IsBalancedBipartite (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ X Y : Set V, X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧ X.ncard = n ∧ Y.ncard = n

def subgraphColorSet (H : G.Subgraph) (χ : G.EdgeLabeling α) : Set α :=
  {c | ∃ e : G.edgeSet, (e : Sym2 V) ∈ H.edgeSet ∧ χ e = c}

noncomputable def subgraphColorCount (H : G.Subgraph) (χ : G.EdgeLabeling α) : ℕ :=
  (subgraphColorSet H χ).ncard

def PengYanConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n₀ ≤ n → (∀ v : Fin n, (n : ℝ) / ((2 : ℕ) : ℝ) ≤ G.degree v) →
      ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
        ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
          (1 / ((2 : ℕ) : ℝ) - ε) * (n : ℝ) ≤ (walkColorCount p χ : ℝ)

end Papers.arxiv_2602_23801
end

open Papers.arxiv_2602_23801

/-- Peng and Yan, Conjecture 5.5. -/
theorem pengYan : Papers.arxiv_2602_23801.PengYanConjecture := by
  sorry

/-- The stronger suggestion fails even on arbitrarily large complete graphs. -/
theorem Obstruction.counterexample (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      N ≤ Fintype.card V ∧ 3 ≤ Fintype.card V ∧
      (∀ v, Fintype.card V ≤ 2 * (⊤ : SimpleGraph V).degree v) ∧
      ∃ χ : (⊤ : SimpleGraph V).EdgeLabeling V, (⊤ : SimpleGraph V).IsProperEdgeColoring χ ∧
        ∀ u (p : (⊤ : SimpleGraph V).Walk u u), p.IsHamiltonianCycle →
          walkColorCount p χ < (⊤ : SimpleGraph V).minDegree := by
  sorry

/-- Cheng et al., Section 5, Theorem 1.6 at c = 1/2. Each side has n vertices. -/
theorem matchingEndpoint.{u,v} :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {α : Type v} {χ : G.EdgeLabeling α}, G.IsProperEdgeColoring χ →
      ∀ {n : ℕ}, n₀ ≤ n → IsBalancedBipartite G n →
      (∀ v, (n : ℝ) / 2 ≤ G.degree v) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        (n : ℝ) / 2 - C * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ subgraphColorCount M χ := by
  sorry
