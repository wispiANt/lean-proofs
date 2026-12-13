module

public import SarvateZhang.MixedPrism
public import SarvateZhang.UniformMatchingThree

@[expose] public section

namespace SarvateZhang

/-- The counting bound is attained throughout the large mixed residue. -/
theorem countingBound_mixed {m n lam : ℕ} (h : OpenClass m n lam)
    (hlarge : 30 ≤ countingBound m n lam) (hwithin : countingBound m n lam ≤ n - 1)
    (hs0 : countingBound m n lam % 6 = 0) (hl : lam % 6 = 1) (hl7 : 7 ≤ lam) :
    IsMinimum m n lam (countingBound m n lam) := by
  apply countingBound_mixed_of_matchingThree h hlarge hwithin hs0 hl hl7
  dsimp only
  intro p hp hfix
  have hn := h.2.2.1
  exact localMatchingThree_relabel (by omega)
    (localMatchingThree_zero hs0 hlarge hn (by omega)) p hp hfix

#print axioms countingBound_mixed

end SarvateZhang
