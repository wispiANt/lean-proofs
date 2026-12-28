module

public import FixedProof.LargeR.Unique

@[expose] public section

namespace FranklLarge

theorem conjecture_of_shifted {r t k n : ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    (H : n + t + r - 3 < 2 * k → ∀ G : Finset (Finset (Fin n)), Admissible r t k G → Shifted G →
      best r t k n ≤ G.card → IsFrankl r t k G) :
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  exact LargeR.conjecture hr ht htk hk H

end FranklLarge
