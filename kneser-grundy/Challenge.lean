module

public import KneserGrundy.Definitions

public section
namespace KneserGrundy

theorem kneser_grundy (n r : ℕ) (hr : 2 ≤ r) (hn : 3 * r ≤ n) :
    IsGreatest {k : ℕ | ∃ p : Fin k → Vertex n r, Legal (graph n r) p}
      ((n - 1).choose (r - 1)) ∧
    (∃ p : Fin ((n - 1).choose (r - 1)) → Vertex n r,
      Legal (graph n r) p ∧ Dominates (graph n r) p) ∧
    grundy (graph n r) = (n - 1).choose (r - 1) := by
  sorry

end KneserGrundy
