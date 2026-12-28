module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic
public import Joined.DirectionalJets

@[expose] public section

open scoped NNReal ContDiff

namespace Window.Pairs

theorem trial_line_regular {D : ℝ × ℝ → ℂ} (hD : ContDiff ℝ 2 D)
    (K : ℝ≥0) (hK : ∀ p, ‖iteratedFDeriv ℝ 2 D p‖ ≤ K)
    (p u : ℝ × ℝ) (hu : ‖u‖ ≤ 1) :
    let F (t : ℝ) := (D (p+t • u)).re
    let G (t : ℝ) := (fderiv ℝ D (p+t • u) u).re
    (∀ t, HasDerivAt F (G t) t) ∧ LipschitzWith K G := by
  intro F G
  let H (x : ℝ × ℝ) := fderiv ℝ D x u
  let L := ContinuousLinearMap.apply ℝ ℂ u
  have hH : ContDiff ℝ 1 H := L.contDiff.comp (hD.fderiv_right (by norm_num))
  have hLip : LipschitzWith K H := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hH.differentiable (by norm_num))
    intro x
    change ‖fderiv ℝ H x‖ ≤ (K : ℝ)
    rw [← norm_iteratedFDeriv_one]
    exact (directional_jet_bound D 1 hD x u).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hK x))
  constructor
  · intro t
    have hline : HasDerivAt (fun z : ℝ => p + z • u) u t := by
      simpa using (((hasDerivAt_id' t).smul_const u).const_add p)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((hD.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hline)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    change |(H (p+x • u)).re - (H (p+y • u)).re| ≤ _
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← dist_eq_norm]
    refine (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, dist_eq_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) hu

end Window.Pairs
