module

public import EvenHulls

@[expose] public section
noncomputable section
namespace EvenHulls

/-- The exact maximum in units of one cell for n regular (2m)-gons. -/
theorem maximum (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) :
    ∃ q : ℝ, IsGreatest (scores m (n-1)) q ∧
      IsGreatest (values m n) (1 + (base m * (n-1 : ℕ) + q) / cellArea m) := by
  exact maximum_of_grid_triples hm hn (grid_triples hm _)

end EvenHulls
