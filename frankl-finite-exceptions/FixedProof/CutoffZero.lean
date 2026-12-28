module

public import FixedProof.CutoffDerivative
public import FixedProof.SmoothSystems

@[expose] public section

open MeasureTheory intervalIntegral

namespace Nonlinear

variable {r : ℕ}

private theorem cutoffIntegrand_continuous (C₀ : ℝ) (i j : Fin r) (x : Fin r → ℝ) :
    Continuous (fun z : ℝ => Real.exp (slope C₀ (x i) * saturation (penaltyArgument i j z x))) := by
  by_cases h : j = i
  · simp only [penaltyArgument, ite_eq_left h]
    exact Real.continuous_exp.comp (continuous_const.mul (smooth_saturation.continuous.comp
      (continuous_id.sub continuous_const)))
  · simp only [penaltyArgument, ite_eq_right h]
    exact Real.continuous_exp.comp (continuous_const.mul (smooth_saturation.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))

/-- Write the zero-cutoff system as an integral over a fixed interval.
This allows spatial differentiation with respect to the coordinates of the score. -/
theorem nonlinear_zero_integral (hr : 2 ≤ r) (C₀ δ α' α : ℝ)
    (W : (Fin r → ℝ) → ℝ) (i j : Fin r) (x : Fin r → ℝ) :
    nonlinearSystem C₀ δ α' α W i j 0 x =
      x j * (rowWeight δ α' α W i x -
        ∫ t in (0 : ℝ)..1, rowWeight δ α' α W i x *
          Real.exp (slope C₀ (x i) * saturation (penaltyArgument i j (t * x j) x))) := by
  let F := fun z : ℝ => nonlinearSystem C₀ δ α' α W i j z x
  let G := fun z : ℝ => rowWeight δ α' α W i x *
    Real.exp (slope C₀ (x i) * saturation (penaltyArgument i j z x))
  have hG : Continuous G := continuous_const.mul (cutoffIntegrand_continuous C₀ i j x)
  have hd (t : ℝ) : HasDerivAt (fun t => F (t * x j)) (G (t * x j) * x j) t := by
    have hlin : HasDerivAt (fun s : ℝ => s * x j) (x j) t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const (x j)
    have hF : HasDerivAt F (G (t * x j)) (t * x j) :=
      system_cutoff_derivative hr C₀ δ α' α W i j x (t * x j)
    have hcomp := hF.comp t hlin
    exact hcomp
  have hc : Continuous (fun t : ℝ => G (t * x j) * x j) :=
    (hG.comp (continuous_id.mul continuous_const)).mul continuous_const
  have H := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have he : F (x j) = rowWeight δ α' α W i x * x j := by
    unfold F nonlinearSystem
    split <;> simp [penalty]
  simp only [one_mul, zero_mul, intervalIntegral.integral_mul_const, he] at H
  change F 0 = x j * (rowWeight δ α' α W i x - ∫ t in (0 : ℝ)..1, G (t * x j))
  linarith only [H]

end Nonlinear
