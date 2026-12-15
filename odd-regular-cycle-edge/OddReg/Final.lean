module

public import Mathlib
public import OddReg.Budget
public import OddReg.Partition

@[expose] public section

/-!
# Conjecture 6.4 for `k ≥ 1`

Conjecture 6.4 of Akbari, Aloni, Beikmohammadi and Clow, *Tight bounds for cycle-edge
decompositions and covers* (arXiv:2509.01901v2, §6): for every `n`-vertex `(2k+1)`-regular
graph `G`, `f_re(G) ≤ n - 1`, where `f_re(G)` is the least number of parts in a partition of
`E(G)` into 2-regular subgraphs and single edges.

`global_budget` (an all-odd edge selection `J` with `|J| + k + 1 ≤ n`, no connectivity
premise) discharges the `hJ` hypothesis of `partition_of_budget`.
-/

namespace OddReg

/-- **Conjecture 6.4** (`k ≥ 1`, `V` nonempty). `Q` is a partition of the edge set into at most
`n - 1` nonempty parts, each a single edge or a subgraph in which every vertex has incidence
0 or 2 (a 2-regular subgraph on the vertices it touches, possibly disconnected). -/
theorem conjecture_6_4 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ x, G.degree x = 2 * k + 1) :
    ∃ Q : Finset (Finset (Sym2 V)), Q.card + 1 ≤ Fintype.card V ∧
      (Q : Set (Finset (Sym2 V))).Pairwise Disjoint ∧
      Q.biUnion id = G.edgeFinset ∧
      ∀ P ∈ Q, P.Nonempty ∧ (P.card = 1 ∨ ∀ x, inc P x = 0 ∨ inc P x = 2) :=
  partition_of_budget G k hk hdeg (global_budget G k hk hdeg)

end OddReg
