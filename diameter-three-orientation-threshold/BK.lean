module

public import BK.Cutoff
public import BK.Lower
public import BK.Upper

@[expose] public section

namespace BK

theorem threshold_of_range {n t : ℕ} (h : RangeOK n t) :
    IsLeast {m : ℕ | SizeForces n m} ((n-2).choose 2 + 4) := by
  have := h.large
  constructor
  · intro G sturdy edges
    exact sufficient h (minTwo sturdy (by omega)) edges
  · intro m hm
    obtain ⟨G,sturdy,edges,bad⟩ := sharpness (n := n) (by omega)
    change SizeForces n m at hm
    by_contra! low
    exact bad (hm G sturdy (by omega))

/-- Sharp size threshold for orientations of diameter at most three. -/
theorem diameter_three (n : ℕ) (hn : 10000 ≤ n) :
    IsLeast {m : ℕ | SizeForces n m} ((n-2).choose 2 + 4) :=
  threshold_of_range (cutoff hn)

end BK
