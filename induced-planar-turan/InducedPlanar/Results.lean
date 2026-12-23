module

public import InducedPlanar.AllLevels
public import InducedPlanar.Cyclic
public import InducedPlanar.AllOrders

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829

namespace PlanarTuran

theorem inducedPathSixPlanarTuran_proof : InducedPathSixPlanarTuranConjecture :=
  exact_of_cascade (splitCoverage_of_cyclic cyclicCoverage) cascade

theorem exact_p6_proof (n : ℕ) (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 6) = 50 * (n-2) / 17 + 1 := by
  rw [inducedPathSixPlanarTuran_proof n hn]
  split <;> omega

end PlanarTuran
