module

public import Chord.ChordIntegrationPolynomialGrowth

@[expose] public section

/-! Derivative of the first τ moment with respect to the tilt
coordinate, and its bounds in the curvature calculation. -/

open Set

namespace Chord.AnalyticKernel

theorem hasDerivAt_curveTau_argument (d : ℕ) (m s : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    HasDerivAt (curveTau d m V)
      (integrand m s/(curveDenominator d m V s)^2) s := by
  have hG := hasDerivAt_g m s
  have hD : HasDerivAt (curveDenominator d m V)
      (V/(d : ℝ)*integrand m s) s :=
    (hG.const_mul (V/(d : ℝ))).const_add 1
  have hP := curveDenominator_pos d m s hV
  convert hG.div hD hP.ne' using 1
  · rfl
  · unfold curveDenominator
    ring

theorem kernelRatio_mul_tauDerivative (d : ℕ) (m : ℝ) {s V : ℝ} (hs : s ≠ 0) (hV : 0 ≤ V) :
    kernelRatio m s*(integrand m s/(curveDenominator d m V s)^2) =
      curveTau d m V s*(1-V/(d : ℝ)*curveTau d m V s) := by
  have h := curveDenominator_pos d m s hV
  unfold kernelRatio curveTau
  field_simp [h.ne',integrand_ne_zero m hs]
  unfold curveDenominator
  ring

theorem curveTau_range_bounds {d : ℕ} (hd : 0 < d) (m s : ℝ) {V : ℝ} (hV : 0 < V) :
    0 ≤ curveTau d m V s ∧ curveTau d m V s ≤ (d : ℝ)/V ∧
      0 ≤ 1-V/(d : ℝ)*curveTau d m V s ∧ 1-V/(d : ℝ)*curveTau d m V s ≤ 1 := by
  have hg := g_nonneg m s
  have hD := curveDenominator_pos d m s hV.le
  have hτ : 0 ≤ curveTau d m V s := div_nonneg hg hD.le
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn : curveTau d m V s ≤ (d : ℝ)/V := by
    unfold curveTau
    apply (div_le_iff₀ hD).mpr
    have he : ((d : ℝ)/V)*curveDenominator d m V s = (d : ℝ)/V+g m s := by
      unfold curveDenominator
      field_simp [hV.ne',hd'.ne']
    rw [he]
    exact le_add_of_nonneg_left (div_nonneg hd'.le hV.le)
  have hh := mul_le_mul_of_nonneg_left hn (div_nonneg hV.le hd'.le)
  rw [show (V/(d : ℝ))*((d : ℝ)/V) = 1 by field_simp [hV.ne',hd'.ne']] at hh
  exact ⟨hτ,hn,sub_nonneg.mpr hh,sub_le_self _ (mul_nonneg (div_nonneg hV.le hd'.le) hτ)⟩

end Chord.AnalyticKernel
