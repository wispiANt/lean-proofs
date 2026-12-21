module

public import DebSokal.Recurrence.ReversedArray
public import DebSokal.Recurrence.Support

/-!
# Triangular support and diagonal positivity

The predicate `Lower` combines a positive diagonal with vanishing above it. Both
properties hold for the reversed array for every offset.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

def Lower (A : Array2) := (∀ i, 0 < A i i) ∧ (∀ i j, i < j → A i j = 0)

theorem original_lower (s : ℝ) (k : ℕ) : Lower (original s k) := by
  constructor
  · simp [original,row,a_first]
  · intro i j hij
    simp [original,not_le.mpr hij]

end DebSokal.Peel
