module

public import ThreeWise.Frequency

@[expose] public section

namespace ThreeWise
theorem scalar33 (x : ℝ) : (2)*x*W 3 x * W 3 x^2 < 1-x := by
  unfold W
  norm_num
  linarith only [sq_nonneg ((x-(447/5000))*(x+(-2053/5000))),sq_nonneg (x-(447/5000)+(4952731/44631240000))]

theorem scalar43 (x : ℝ) : (5/4)*x*W 4 x * W 3 x^2 < 1-x := by
  unfold W
  norm_num
  linarith only [sq_nonneg ((x-(99/1250))*(x+(-5687/15000))),sq_nonneg (x-(99/1250)+(961949/4305157500))]

theorem scalar42 (x : ℝ) : (2)*x*W 4 x * W 2 x^2 < 1-x := by
  unfold W
  norm_num
  linarith only [sq_nonneg ((x-(969/10000))*(x+(-5281/10000))),sq_nonneg (x-(969/10000)+(2921459/3514610000))]

private theorem raw23 (x : ℝ) : x*(1-2*x)*(1-3*x)^2 < (1-x/2)*(236/1000)*(427/1000)^2 := by
  linarith only [sq_nonneg ((x-(241/2500))*(x+(-913/1875))),sq_nonneg (x-(241/2500)+(-4420327/23143320000))]

theorem scalar_shift {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ 2*x) (hx : x < 1) :
    y*W 4 x*W 3 y^2 < 1-x := by
  have hm : (1-4*x)*(1-y/2) ≤ (1-2*y)*(1-x) := by linarith
  have hh := mul_le_mul_of_nonneg_right hm (mul_nonneg hy (sq_nonneg (1-3*y)))
  have ht := mul_lt_mul_of_pos_right (raw23 y) (sub_pos.mpr hx)
  unfold W
  norm_num
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-y/2 by linarith)
  linarith only [hh,ht]

end ThreeWise
