module

public import SarvateZhang.ExactMinimum
public import SarvateZhang.PrimitiveStar
public import SarvateZhang.ReflectionNearStar
public import SarvateZhang.StarIndexTwoOne

@[expose] public section

namespace SarvateZhang

/-- The index-two star layer with two fewer allocations than two ordinary
star layers at sizes four modulo six. -/
theorem starPartition_indexTwo_one {s : ℕ} (hs : s % 6 = 4) (hs28 : 28 ≤ s) :
    NewPairPartition 2 s (2*(s-4)) (· = .star) := by
  let r := (s-4)/6
  have h : s=6*r+4 := by omega
  have hr : 4 ≤ r := by omega
  exact starPartition_indexTwo_one_of_pairings h hr (exists_nearStarPairings hr)

/-- The exact minimum number of new points for the Sarvate–Zhang open class. -/
theorem sarvateZhangMinimum {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam (minimumExtra m n lam) :=
  minimumExtra_of_star_layers starPartition_indexTwo_one starPartition_saturated_primitive h

#print axioms sarvateZhangMinimum

end SarvateZhang
