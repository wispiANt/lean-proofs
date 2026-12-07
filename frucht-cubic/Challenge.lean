module

public import Mathlib

public section

universe u
noncomputable section
open scoped Classical

theorem frucht_cubic (G : Type u) [Group G] [Finite G] :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.Connected ∧ (∀ v, H.degree v = 3) ∧ Nonempty ((H ≃g H) ≃* G) := by
  sorry
