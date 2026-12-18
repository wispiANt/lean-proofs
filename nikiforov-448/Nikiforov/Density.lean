module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Nikiforov.Density

/-- Difference of the two density bounds at the integer endpoints q = 0,1.
Here j = r-3 and w = n⁻². -/
def gap (j : ℝ) (q : ℕ) (w : ℝ) :=
  let r := j+3
  let t := j+2
  let b := t/r
  let c := 5*t/(6*j+17)
  b^(2+q)*(1-(2+(q:ℝ))*r*w/(4*b))*(1+(1+(1-(q:ℝ))*2*(j+1)/r)/t^2)
    - c^(1+q)*(1-2*w/c)

set_option maxHeartbeats 2000000
variable {j : ℝ}

theorem zero_left (hj : 0 ≤ j) : 0 < gap j 0 0 := by
  refine lt_of_lt_of_eq (b := (19+20*j+8*j^2+4*j^3+j^4)/((j+3)^3*(6*j+17))) (by positivity) ?_
  norm_num [gap]
  field_simp
  ring

theorem zero_right (hj : 0 ≤ j) : 0 < gap j 0 (1/(j+4)^2) := by
  refine lt_of_lt_of_eq (b := (2287+3741*j+2240*j^2+680*j^3+211*j^4+89*j^5+22*j^6+2*j^7)/
    (2*(j+2)*(j+3)^3*(j+4)^2*(6*j+17))) (by positivity) ?_
  norm_num [gap]
  field_simp
  ring

theorem one_left (hj : 0 ≤ j) : 0 < gap j 1 0 := by
  refine lt_of_lt_of_eq (b := (190+397*j+471*j^2+306*j^3+95*j^4+11*j^5)/
    ((j+3)^3*(6*j+17)^2)) (by positivity) ?_
  norm_num [gap]
  field_simp
  ring

theorem one_right (hj : 0 ≤ j) : 0 < gap j 1 (1/(j+4)^2) := by
  refine lt_of_lt_of_eq (b := (9865+14766*j+15450*j^2+15470*j^3+9985*j^4+3516*j^5+624*j^6+44*j^7)/
    (4*(j+3)^3*(j+4)^2*(6*j+17)^2)) (by positivity) ?_
  norm_num [gap]
  field_simp
  ring

end Nikiforov.Density
