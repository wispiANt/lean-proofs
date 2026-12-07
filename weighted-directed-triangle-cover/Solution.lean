module

public import Tuza.Basic
import Tuza.Proof

public section

namespace Tuza

/-- The weighted cyclic-triangle covering number is at most 7/4 of the fractional packing maximum. -/
theorem weighted_cover_le : WeightedBound := proveWeightedBound

#print axioms weighted_cover_le

end Tuza
