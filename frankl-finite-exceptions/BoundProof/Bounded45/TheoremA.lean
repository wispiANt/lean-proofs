module

public import BoundProof.Bounded45.PropositionFixed
public import BoundProof.Bounded45.PropositionDiverging

@[expose] public section

/-! Theorem A with the two exact inputs from the chord challenge. -/

namespace Bounded45

open FranklLarge

theorem theoremA (hI : InequalityI) (hIP : InequalityIP)
    (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℕ, ∀ r t k n : ℕ, C ≤ r → r ≤ 100 * t → t ≤ k →
      r * k ≤ (r - 1) * n → (n : ℝ) - t ≤ (1 - σ) * r * ((n : ℝ) - k) →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) :=
  assembleTheoremA (proposition6_1_fixed hI) (proposition6_1_diverging hIP) σ hσ hσ'

end Bounded45
