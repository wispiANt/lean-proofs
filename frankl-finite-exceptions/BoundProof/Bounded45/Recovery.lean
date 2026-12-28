module

public import BoundProof.Bounded45.Setup
public import BoundProof.First45.Bridge

@[expose] public section

/-! Applying Theorem R at a rank obtained from the localisation in §6. -/

open Finset FranklLarge
open scoped Topology

namespace Bounded45

/-- A rank-dense competing family satisfying Theorem R's three gaps is the initial
model. The comparison with this index alone is enough for this step. -/
theorem initialModel_of_denseRank (α : ℝ) (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r₀ : ℕ, ∀ (r t k d n K : ℕ),
      r₀ ≤ r → r ≤ 100 * t → k + d = n → K < d → t + r * K < n →
      (r : ℝ) * K ≤ (1 - 2 * α) * (t + r * K) →
      (1 + 2 * α) * ((n : ℝ) - (t + r * K)) ≤ r * (d - K) →
      (d : ℝ) - K ≤ 3 / 5 * ((n : ℝ) - (t + r * K)) →
      ∀ (F : Finset (Finset (Fin n))), Admissible r t k F → Shifted F →
      (frankl k K (initial n (t + r * K))).card ≤ F.card →
      (1 - δ) * (rankSets k K (initial n (t + r * K))).card ≤
        ((F ∩ rankSets k K (initial n (t + r * K))).card : ℝ) →
      F = frankl k K (initial n (t + r * K)) := by
  obtain ⟨δ, hδ, r₀, hR⟩ := First45.recovery α hα hα'
  refine ⟨δ, hδ, r₀, fun r t k d n K hr₀ htr hkd hK hm h1 h2 h3 F hF hshift hcard hden => ?_⟩
  obtain ⟨hle, heq⟩ := hR r t k d n K hr₀ htr hkd hK hm h1 h2 h3 F hF hshift hden
  exact heq (le_antisymm hle hcard)

end Bounded45
