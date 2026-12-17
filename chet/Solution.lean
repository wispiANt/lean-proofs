module

public import Chet

public section

namespace Chet

theorem conjecture437 (n : ℕ) (hn : 2 ≤ n) (h : ℕ → ℝ)
    (hc : Construction (n-1) h) (i j : Fin (n-1+1)) :
    0 ≤ matrix (n-1) h i j := by
  exact nonnegative (by omega) hc i j

theorem exists_construction (n : ℕ) (hn : 2 ≤ n) : ∃ h : ℕ → ℝ, Construction (n-1) h := by
  exact exists_parameters (by omega)

end Chet
