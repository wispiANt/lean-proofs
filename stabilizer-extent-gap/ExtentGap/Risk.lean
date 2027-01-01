module
public import ExtentGap.Union

noncomputable section
@[expose] public section
namespace ExtentGap

def threshold (n L : ℕ) := Real.sqrt (2^L / (2:ℝ)^n)

theorem scale_sq (n : ℕ) : (scale n)^2 = ((2:ℝ)^n)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity)]

theorem single_risk {n k m L : ℕ}
    (hc : 2^(4*n*(k+1)) * momentCount k m * 2^(n+1) ≤ 2^(k*m + L*m)) :
    (2:ℝ)^(4*n*(k+1)) * ((scale n * scale k)^(2*m) * momentCount k m /
      threshold n L ^ (2*m)) ≤ 1 / 2^(n+1) := by
  have h : (2:ℝ)^(4*n*(k+1)) * momentCount k m * 2^(n+1) ≤ 2^(k*m + L*m) := by
    exact_mod_cast hc
  rw [pow_add (2:ℝ) (k*m),pow_mul,pow_mul (2:ℝ) k,pow_mul (2:ℝ) L] at h
  rw [pow_mul, pow_mul _ 2, mul_pow, scale_sq, scale_sq, threshold, pow_mul _ 2,
    Real.sq_sqrt (by positivity), div_pow, mul_pow, inv_pow, inv_pow]
  field_simp
  linarith

end ExtentGap
