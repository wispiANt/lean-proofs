module

public import TT3Asymptotic.Main

public section

/-!
# Proved solution

The statement of `Challenge.lean`, proved by `TT3Asymptotic.asymptotic_packing`.
-/

namespace TT3Asymptotic

theorem asymptotic_tt3_packing (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ adj : Fin n → Fin n → Prop, IsTournament adj →
      ∃ P : Finset (Fin n × Fin n × Fin n), IsTT3Packing adj P ∧
        (n : ℝ) ^ 2 / 6 - ε * (n : ℝ) ^ 2 ≤ (P.card : ℝ) :=
  asymptotic_packing ε hε

end TT3Asymptotic
