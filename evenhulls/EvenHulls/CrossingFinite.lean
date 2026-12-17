module

public import EvenHulls.Common
public import EvenHulls.CrossingCovered
public import EvenHulls.OctagonBound
public import EvenHulls.StarFive
public import EvenHulls.CloneSeven

@[expose] public section
noncomputable section
namespace EvenHulls

/-- Sizes left after the octagon argument and the continuous comparisons.
Here s counts steps, so the number of cells is s+1. -/
def residual (m s : ℕ) : Prop :=
  (s = 3 ∧ 5 ≤ m ∧ m ≤ 19) ∨
  (s = 4 ∧ (m = 5 ∨ m = 6 ∨ 8 ≤ m ∧ m ≤ 11)) ∨
  (s = 5 ∧ (m = 8 ∨ m = 9)) ∨
  ((s = 6 ∨ s = 8 ∨ s = 9) ∧ m = 8)

theorem maximum_outside_residual {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    (h : ¬ residual m (n-1)) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  by_cases hsmall : n ≤ 3
  · exact maximum_covered hm hn (.inr hsmall)
  unfold residual at h
  by_cases h₄ : m = 4
  · subst m
    apply maximum_of_grid_triples hm hn
    intro a b c _ _ _ _ u hu v hv w hw
    exact Octagon.three_bound a b c hu hv hw
  by_cases h₅ : m = 5
  · subst m
    exact maximum_of_comparison hm hn (Triangle.comparison_five (by omega))
  by_cases h₇ : m = 7
  · subst m
    exact maximum_of_comparison hm hn (Triangle.seven_comparison (by omega))
  apply maximum_of_covered hm hn
  unfold Triangle.covered
  omega

end EvenHulls
