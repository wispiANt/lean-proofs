module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Joined.PoissonReference

@[expose] public section

/-! The weights in (5.4) are the same decreasing function with complementary
decay parameters. -/

open Real

noncomputable section

namespace Diffuse

theorem negativeTiltWeight_complement (d y : ℝ) (hy : 0 < y) :
    negativeTiltWeight d y = positiveTiltWeight (1 - d) y := by
  unfold negativeTiltWeight positiveTiltWeight
  have he := Real.exp_pos y
  have hn := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
  rw [show -(1 - d) * y = d * y + -y by ring, Real.exp_add, Real.exp_neg]
  field_simp

def positiveTiltWeightDeriv (a y : ℝ) : ℝ :=
  (-a * Real.exp (-a * y) * (1 - Real.exp (-y)) -
    Real.exp (-a * y) * Real.exp (-y)) / (1 - Real.exp (-y)) ^ 2

theorem positiveTiltWeight_hasDerivAt (a y : ℝ) (hy : 0 < y) :
    HasDerivAt (positiveTiltWeight a) (positiveTiltWeightDeriv a y) y := by
  have hd : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  have hq := (((hasDerivAt_id y).const_mul (-a)).exp).div
    (((hasDerivAt_id y).neg.exp).const_sub 1) hd.ne'
  change HasDerivAt (fun x => Real.exp (-a * x) / (1 - Real.exp (-x))) _ y
  change HasDerivAt (fun x => Real.exp (-a * x) / (1 - Real.exp (-x)))
    ((Real.exp (-a * y) * (-a * 1) * (1 - Real.exp (-y)) -
      Real.exp (-a * y) * -(Real.exp (-y) * -1)) / (1 - Real.exp (-y)) ^ 2) y at hq
  convert hq using 1
  unfold positiveTiltWeightDeriv
  ring

theorem positiveTiltWeightDeriv_neg (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    positiveTiltWeightDeriv a y < 0 := by
  have hd : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  unfold positiveTiltWeightDeriv
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hd)
  exact sub_neg_of_lt ((mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ha)
    (Real.exp_pos _)) hd).trans (mul_pos (Real.exp_pos _) (Real.exp_pos _)))

end Diffuse
