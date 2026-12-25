module

public import Shen.Structure.Skeleton
public import Shen.Structure.Sampling.Cells
public import Shen.Structure.Sampling.Rounding
public import Shen.Structure.Circulation.WeightsExist
public import Shen.Structure.Correction.CorrectionExists

@[expose] public section
namespace BrualdiShen

/-- For sufficiently large r in the range of `CrossingTheorem`, a balanced board tiles
if more than `(radius r)^4 * c^3` ordered triples are robust at threshold `(radius r)^4`. -/
theorem crossing : CrossingTheorem :=
  Crossing.crossing_of_parts Sampling.cells_exist Crossing.weights_exist
    Sampling.rounding_exists Crossing.correction_exists

/-- For positive even m ≤ n with m sufficiently large, every balanced untileable
board is short and close to a balanced paired signed staircase. -/
theorem counterexample_stability : ∃ M : ℕ, ∀ {m n : ℕ}, 0 < m → 0 < n → Even m → Even n → m ≤ n → M ≤ m →
    ∀ A : Board m n, Balanced A → ¬ Tiles A →
      2*n < m^6 ∧ ∃ B : Board m n, Balanced B ∧ Paired B ∧ SignedStaircase B ∧
        m * edits A B ^ 400000 ≤ (390*m*n)^400000 :=
  stability_of_crossing crossing

end BrualdiShen
