module

public import Threewise

public section
namespace Threewise

/-- Frankston, Kahn and Narayanan, section 4. -/
theorem regular_increasing :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset (Finset (Fin n)),
      Intersects A → Regular A → Increasing A → Bound A c := by
  exact main

/-- Ellis and Narayanan, Conjecture 3.1, with a common constant for both classes. -/
theorem symmetric :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset (Finset (Fin n)),
      Intersects A → (Symmetric A ∨ (Regular A ∧ Increasing A)) → Bound A c := by
  obtain ⟨c,hc,h⟩ := main
  refine ⟨c,hc,?_⟩
  intro n hn A ha hA
  rcases hA with hs|⟨hr,hu⟩
  · exact lift_symmetric (h n hn) ha hs
  · exact h n hn A ha hr hu

end Threewise
