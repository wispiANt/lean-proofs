module

public import Chord.PoissonEnvelope
public import Chord.RankSmallDeficit
public import Chord.PoissonJPositive

@[expose] public section

/-! A quantitative bound on adjacent Poisson quantile spacing in
the large-deficit chord regime. -/

open Set MeasureTheory
open scoped Interval

namespace Chord

theorem poisCDF_succ_eq_add_slope (k : ℕ) (u : ℝ) :
    poisCDF (k+1) u = poisCDF k u+poissonSlope (k+1) u := by
  unfold poisCDF poissonSlope
  rw [Finset.sum_range_succ (n := k+1),mul_add,mul_div_assoc]

end Chord
