module

public import Mathlib

@[expose] public section

/-!
# Conjecture 6.4 of Akbari, Aloni, Beikmohammadi and Clow

S. Akbari, J. Aloni, A. Beikmohammadi, A. Clow, *Tight bounds for cycle-edge decompositions
and covers*, arXiv:2509.01901v2, Conjecture 6.4: for every `n`-vertex `(2k+1)`-regular graph
`G`, `fre(G) ≤ n - 1`.

Definitions as in §1 of the paper. A *cycle-edge decomposition* of `G` is a partition
`E₁, …, Eₘ` of `E(G)` such that each graph `Hᵢ = (V(Eᵢ), Eᵢ)` is a 2-regular graph or a single
edge; `fre(G)` is the least number `m` of parts of such a decomposition. Here an edge set `P` is
*2-regular* when every vertex lies on `0` or `2` edges of `P` (every vertex of `V(P)` has degree
`2` in `P`; the graph may be disconnected, a disjoint union of cycles). The parts of a partition
are nonempty and pairwise disjoint, and their union is `E(G)`.

`n` is `Fintype.card V`. The vertex type is assumed nonempty to match the intended positive-order
bound. In Lean, `Fintype.card V - 1` is natural-number subtraction and is `0` on the empty type.
Every `k ≥ 0` is covered; `k = 0` (1-regular graphs, perfect matchings) is the case
where every part is a single edge.
-/

namespace CycleEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge set `P` is 2-regular: every vertex lies on exactly `0` or `2` edges of `P`. -/
def IsTwoRegular (P : Finset (Sym2 V)) : Prop :=
  ∀ x : V, (P.filter fun e => x ∈ e).card = 0 ∨ (P.filter fun e => x ∈ e).card = 2

/-- `Q` is a cycle-edge decomposition of `G`: a partition of `E(G)` into nonempty, pairwise
disjoint parts, each a single edge or a 2-regular edge set. -/
def IsCycleEdgeDecomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset (Finset (Sym2 V))) : Prop :=
  (Q : Set (Finset (Sym2 V))).Pairwise Disjoint ∧
    Q.biUnion id = G.edgeFinset ∧
    ∀ P ∈ Q, P.Nonempty ∧ (P.card = 1 ∨ IsTwoRegular P)

/-- `fre(G)`: the least number of parts of a cycle-edge decomposition of `G`. -/
noncomputable def fre (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {m | ∃ Q : Finset (Finset (Sym2 V)), IsCycleEdgeDecomposition G Q ∧ Q.card = m}

/-- **Conjecture 6.4.** Every `n`-vertex `(2k+1)`-regular graph `G` has `fre(G) ≤ n - 1`. -/
theorem conjecture_6_4 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : G.IsRegularOfDegree (2 * k + 1)) :
    fre G ≤ Fintype.card V - 1 := by
  sorry

end CycleEdge
