module

public import EvenHulls.CrossingUpper
public import EvenHulls.OctagonBound
public import EvenHulls.CutsSmallMain
public import EvenHulls.One

@[expose] public section
noncomputable section
namespace EvenHulls

/-- Every three-label contribution is dominated by a count vector
of the same total mass, including the small grid exceptions. -/
theorem grid_triples {m : ℕ} (hm : 4 ≤ m) (s : ℕ) : GridTripleBound m s := by
  intro a b c ha hb hc _ u hu v hv w hw
  rcases hm.eq_or_lt with rfl | h
  · exact Octagon.three_bound a b c hu hv hw
  by_cases he : Triangle.exceptional m (a+b+c)
  · exact Triangle.exceptional_triangle h ha hb hc he hu hv hw
  · exact Triangle.ordinary_triangle h ha hb hc he hu hv hw

end EvenHulls
