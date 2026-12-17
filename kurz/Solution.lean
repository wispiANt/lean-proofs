module

public import Kurz

public section
open Filter

/-- Kurz, Divisible Codes, v5, Conjecture 11.13, printed page 100.
We extend the multiplier to zero, where no splitting is required. -/
theorem Kurz.conjecture_11_13 :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ r : ℕ, 0 < r → 0 < f r ∧ Kurz.Universal r (f r) := by
  exact Kurz.growing Kurz.simplex Kurz.eventual_splitting
