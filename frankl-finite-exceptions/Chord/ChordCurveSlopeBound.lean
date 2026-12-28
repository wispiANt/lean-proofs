module

public import Chord.KernelMomentBounds

@[expose] public section

/-! A pointwise bound for the derivative in an arbitrary parameter direction. -/

namespace Chord.AnalyticKernel

noncomputable def curveSlope (d : ℕ) (m δ V M D W s : ℝ) : ℝ :=
  curveWeight d m δ V s *
    (-(M+D)*s-(1+1/(d : ℝ))*(W*g m s-V*M*g₁ m s)/curveDenominator d m V s)

theorem abs_curveSlope_le {d : ℕ} (hd : 0 < d) (m δ M D W s : ℝ)
    {V : ℝ} (hV : 0 < V) :
    |curveSlope d m δ V M D W s| ≤ curveWeight d m δ V s *
      ((|D|+((d : ℝ)+2)*|M|)*|s|+((d : ℝ)+1)*|W|/V) := by
  let N := curveDenominator d m V s
  have hN : 0 < N := curveDenominator_pos d m s hV.le
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hg := g_nonneg m s
  have hcap : g m s ≤ (d : ℝ)/V*N := by
    -- Moving the positive factor to the left avoids a bound on g itself.
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hV).mpr
    dsimp [N, curveDenominator]
    rw [mul_add, mul_one, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ V hdR.ne']
    linarith only [hdR]
  have hB : |W*g m s-V*M*g₁ m s| ≤
      (|W|+V*|M| *|s|)*g m s := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hg, abs_of_pos hV]
    have hp := mul_le_mul_of_nonneg_left (g₁_abs_le m s)
      (mul_nonneg hV.le (abs_nonneg M))
    linarith only [hp]
  have hQ : |W*g m s-V*M*g₁ m s|/N ≤ (|W|+V*|M| *|s|)*((d : ℝ)/V) := by
    have hC : 0 ≤ |W|+V*|M| *|s| := by positivity
    apply (div_le_iff₀ hN).mpr
    exact hB.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hC)
  have hC : 0 ≤ 1+1/(d : ℝ) := by positivity
  have hA : |(-(M+D))*s| ≤ (|M|+|D|)*|s| := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  have hSecond : |(1+1/(d : ℝ))*(W*g m s-V*M*g₁ m s)/N| ≤
      (1+1/(d : ℝ))*((|W|+V*|M| * |s|)*((d : ℝ)/V)) := by
    rw [abs_div, abs_mul, abs_of_nonneg hC, abs_of_pos hN, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hQ hC
  rw [curveSlope, abs_mul, abs_of_nonneg (curveWeight_pos d m δ s hV.le).le]
  apply mul_le_mul_of_nonneg_left _ (curveWeight_pos d m δ s hV.le).le
  change |(-(M+D))*s-(1+1/(d : ℝ))*(W*g m s-V*M*g₁ m s)/N| ≤ _
  refine (abs_sub _ _).trans ((add_le_add hA hSecond).trans_eq ?_)
  field_simp [hdR.ne', hV.ne']
  ring

end Chord.AnalyticKernel
