module

public import Joined.Recover.LogWidthTransfer

@[expose] public section

namespace Window.Recover

/-- The loss from the transverse enlargement after dividing by its radius.
This is the origin of the exponent one quarter in G3. -/
theorem log_width_section_budget {β Z C mass defect growth : ℝ}
    (hβ : 0 < β) (hZ : 0 < Z)
    (hGrowth : growth ≤ C*β*Z*(1+Z)*mass)
    (hSections : β^(3/4 : ℝ)*Z*defect/5 ≤ growth) :
    defect ≤ 5*C*β^(1/4 : ℝ)*(1+Z)*mass := by
  have hb : 0 < β^(3/4 : ℝ) := Real.rpow_pos_of_pos hβ _
  have he : β^(3/4 : ℝ)*β^(1/4 : ℝ)=β := by
    rw [← Real.rpow_add hβ,show (3/4 : ℝ)+1/4=1 by norm_num,Real.rpow_one]
  apply le_of_mul_le_mul_left _ (mul_pos hb hZ)
  calc
    _ = 5*(β^(3/4 : ℝ)*Z*defect/5) := by ring
    _ ≤ 5*(C*β*Z*(1+Z)*mass) := mul_le_mul_of_nonneg_left (hSections.trans hGrowth) (by norm_num)
    _ = 5*(C*(β^(3/4 : ℝ)*β^(1/4 : ℝ))*Z*(1+Z)*mass) := by rw [he]
    _ = _ := by ring

/-- Convert the Gaussian-mass normalization to the benchmark block
normalization after the relative error is below one half. -/
theorem log_width_relative_budget {φ benchmark β Z C distance : ℝ}
    (hβ : 0 ≤ β) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hBenchmark : φ/2 ≤ benchmark)
    (hDistance : distance ≤ C*β^(1/4 : ℝ)*(1+Z)*φ) :
    distance ≤ 2*C*β^(1/4 : ℝ)*(1+Z)*benchmark := by
  have h := mul_le_mul_of_nonneg_left (show φ ≤ 2*benchmark by linarith only [hBenchmark])
    (show 0 ≤ C*β^(1/4 : ℝ)*(1+Z) by positivity)
  exact hDistance.trans (h.trans_eq (by ring))

end Window.Recover
