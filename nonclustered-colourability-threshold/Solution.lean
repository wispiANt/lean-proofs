module

public import Friedgut212

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is
`Friedgut212.counterexample_proof` in `Friedgut212/Basic.lean`.
-/

open Filter Asymptotics

namespace Friedgut212

open TripleSystem

theorem counterexample :
    ∃ G : ℕ → TripleSystem,
      Tendsto (fun n => Fintype.card (G n).V) atTop atTop ∧
      Nonclustered G ∧ A4 G ∧
      ∃ p : ℕ → ℝ, ProbSeq p ∧ p =o[atTop] (fun n => (G n).pH) ∧ FailsWhp G p :=
  counterexample_proof

end Friedgut212
