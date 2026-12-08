module

public import FracC4

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proofs are in
`FracC4/Eulerian.lean` (fractional packings of Eulerian orientations of `K_{r,c}`),
`FracC4/Packing.lean` (integral packings, Theorem 1(b)) and `FracC4/Tournament.lean`
(regular tournaments).
-/

namespace FracC4

namespace Bipartite

variable {r c : ℕ}

theorem fractional_c4_eulerian (A : Fin r → Fin c → Bool) (hA : IsEulerian A) :
    ∃ w, IsFracPacking A w ∧ ∑ t, w t = (r : ℝ) * c / 4 :=
  fractional_c4_eulerian_proof A hA

theorem fractional_c4_eulerian_le (A : Fin r → Fin c → Bool)
    (w : Fin r × Fin c × Fin r × Fin c → ℝ) (hw : IsFracPacking A w) :
    ∑ t, w t ≤ (r : ℝ) * c / 4 :=
  fractional_c4_eulerian_le_proof A w hw

theorem c4_packing_eulerian (A : Fin r → Fin c → Bool) (hA : IsEulerian A) (hrc : r ≤ c) :
    ∃ S, IsPacking A S ∧ (r : ℝ) * c / 4 * (1 - Real.sqrt (2 * r / c)) ≤ S.card :=
  c4_packing_eulerian_proof A hA hrc

end Bipartite

namespace Tournament

variable {n : ℕ}

theorem fractional_c4_regular_tournament (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hT : IsRegularTournament adj) :
    ∃ w, IsFracPacking adj w ∧ (n : ℝ) * (n - 3) / 8 ≤ ∑ t, w t :=
  fractional_c4_regular_tournament_proof adj hT

end Tournament

end FracC4
