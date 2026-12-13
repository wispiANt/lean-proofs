module

public import SarvateZhang.StarCountingBands
public import SarvateZhang.StarCycleFive

@[expose] public section

namespace SarvateZhang

/-- Counting-bound attainment for the large star residue at sizes zero modulo six. -/
theorem countingBound_star_zero {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 30 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs0 : countingBound m n lam % 6 = 0) (hl : lam % 6 = 5) :
    IsMinimum m n lam (countingBound m n lam) := by
  let s := countingBound m n lam
  have hn := h.2.2.1
  have hsize : s+5 ≤ n := by dsimp [s]; omega
  letI : NeZero s := ⟨by dsimp [s]; omega⟩
  apply isMinimum_of_works h
  apply works_of_shapeFills (countingBound_star_zero_partition h hlarge hwithin hs0 hl)
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact IsLocalFill.liftIndexBySix (localStarFive_zero hs0 hlarge hn hsize)
    (emptyLayer_zero hs0 (by omega) hn hsize) (by omega) (by omega)

#print axioms countingBound_star_zero

end SarvateZhang
