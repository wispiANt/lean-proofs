module

public import Tuza32

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proof combines the
packing lower bound `Tuza32.P_all` (`Tuza32/Assembly.lean`) with the bipartition cover
`Tuza32.tau_le_two_nu` (`Tuza32/Cover.lean`).
-/

namespace Tuza32

theorem tuza_tournaments (n : ℕ) (adj : Fin n → Fin n → Prop) (hT : IsTournament adj) :
    ∃ (C : Finset (Sym2 (Fin n))) (P : Finset (Fin n × Fin n × Fin n)),
      IsCover adj C ∧ IsPacking adj P ∧ C.card ≤ 2 * P.card :=
  tau_le_two_nu n (P_all n) adj hT

end Tuza32
