module

public import ColourRange
public import EqualAll

@[expose] public section

namespace AllColours

theorem balanced_from_34 {r : ℕ} (hr : 34 ≤ r) : TwoColours.Balanced r :=
  TwoColours.balanced_from_four (by omega)

/-- Uniform in the hypergraph for each fixed positive colour count and
each rank in [1,3] or [34,∞). -/
theorem proved_ranks (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (range : r ≤ 3 ∨ 34 ≤ r) : Colour r k := by
  rcases range with h|h
  · exact small hr h k hk
  exact colour_of_balanced (by omega) (balanced_from_34 h) k hk

end AllColours
