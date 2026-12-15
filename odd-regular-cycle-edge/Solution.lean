module

public import OddReg

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is in `OddReg.Main`.
-/

namespace CycleEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Conjecture 6.4.** Every `n`-vertex `(2k+1)`-regular graph `G` has `fre(G) ≤ n - 1`. -/
theorem conjecture_6_4 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : G.IsRegularOfDegree (2 * k + 1)) :
    fre G ≤ Fintype.card V - 1 :=
  OddReg.Main.conjecture_6_4 G k hreg

end CycleEdge
