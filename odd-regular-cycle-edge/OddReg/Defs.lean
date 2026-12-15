module

public import Mathlib

@[expose] public section

/-!
# Cycle-edge decompositions: definitions

The definitions of `Challenge.lean`, verbatim; the theorem is proved in `OddReg.Main`.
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

end CycleEdge
