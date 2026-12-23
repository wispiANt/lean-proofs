module

public import Harmonic.Bounds
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Filter Topology
noncomputable section
namespace Harmonic

def parameter (L : ℝ) := Real.sqrt (Real.sqrt (9*L/2) / (1 + Real.sqrt (9*L/2)))

theorem parameter_lt (L : ℝ) : parameter L < 1 := by
  unfold parameter
  rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by positivity)]
  linarith

theorem cost {L : ℝ} (hl : 0 ≤ L) :
    2/9 * parameter L ^ 4 / (1 - parameter L^2)^2 = L := by
  unfold parameter
  rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have h := Real.sq_sqrt (show 0 ≤ 9*L/2 by positivity)
  have he : 1 - Real.sqrt (9*L/2) / (1 + Real.sqrt (9*L/2)) =
      1 / (1 + Real.sqrt (9*L/2)) := by field_simp; ring
  rw [he]
  field_simp
  linarith

theorem example_bound {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hx' : x ≤ 1) :
    (1-x)^2 * (3/2 * (t^4*x) / (1-t^2*x)^2) ≤ 2/9 * t^4 / (1-t^2)^2 := by
  have hd : 0 < 1-t^2 := by nlinarith
  have hd' : 1-t^2 ≤ 1-t^2*x := by nlinarith
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left (profile hx') (pow_nonneg ht 4)])
    (by positivity) (pow_le_pow_left₀ hd.le hd' 2)

/-- The explicit witnesses approach the sharp coefficient from below. -/
theorem parameter_limit :
    Tendsto (fun L => parameter L ^ 4 / L) (𝓝[>] 0) (𝓝 (9/2)) := by
  have H : Continuous (fun L : ℝ => 9/2 / (1 + Real.sqrt (9*L/2))^2) := by
    fun_prop (disch := intro x; positivity)
  have T := H.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, zero_div, Real.sqrt_zero, add_zero, one_pow, div_one] at T
  refine T.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  change 0 < L at hL
  unfold parameter
  rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

end Harmonic
