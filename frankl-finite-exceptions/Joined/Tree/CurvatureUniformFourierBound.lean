module

public import Joined.Tree.CurvatureFourier

@[expose] public section

open Filter MeasureTheory Set
open scoped FourierTransform

namespace WindowTree

/-- Compactly supported Fourier weights have an L¹ bound uniform
over a family with common support and derivative bounds. -/
theorem curvature_uniform_fourier_bound (f : ℝ → ℂ) (u A B : ℝ)
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Set.Icc (-u) u)
    (h₀ : ∀ x, ‖f x‖ ≤ A) (h₂ : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ B) :
    (∫ x, ‖𝓕 f x‖) ≤ Real.pi*(2*u)*(A+(4*Real.pi^2)⁻¹*B) := by
  have hsupport (k : ℕ) : tsupport (iteratedDeriv k f) ⊆ tsupport f := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using (Subset.rfl : tsupport f ⊆ tsupport f)
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact fun x hx => ih (tsupport_deriv_subset (f := iteratedDeriv k f) hx)
  have hi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
      (hs.of_isClosed_subset (isClosed_tsupport _) (hsupport k))
  have hbound (g : ℝ → ℂ) (hg : tsupport g ⊆ Icc (-u) u)
      (A : ℝ) (hA : 0 ≤ A) (h : ∀ x, ‖g x‖ ≤ A) :
      (∫ x, ‖g x‖) ≤ 2*u*A := by
    have hInd : Integrable (indicator (Icc (-u) u) (fun _ : ℝ => A)) :=
      (integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hl (x : ℝ) : ‖g x‖ ≤ indicator (Icc (-u) u) (fun _ : ℝ => A) x := by
      by_cases hx : x ∈ Icc (-u) u
      · simpa only [indicator_of_mem hx] using h x
      · have hg₀ : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hg h))
        rw [hg₀,norm_zero,indicator_of_notMem hx]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hInd
      (Eventually.of_forall hl)).trans_eq ?_
    rw [integral_indicator_const A measurableSet_Icc, measureReal_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul]
    ring
  let a₀ := ∫ x, ‖f x‖
  let a₂ := ∫ x, ‖iteratedDeriv 2 f x‖
  let b := a₀+(4*Real.pi^2)⁻¹*a₂
  have hpoint (x : ℝ) : ‖𝓕 f x‖ ≤ b*((1+x^2)⁻¹) := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm ‖𝓕 f x‖] using Real.one_add_sq_mul_norm_fourier_le hf hi x)
  have h := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_inv_one_add_sq.const_mul b) (Eventually.of_forall hpoint)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at h
  refine h.trans ?_
  have h₀' : a₀ ≤ 2*u*A := hbound f hsupp A hA h₀
  have h₂' : a₂ ≤ 2*u*B := hbound (iteratedDeriv 2 f) ((hsupport 2).trans hsupp) B hB h₂
  have h' := mul_le_mul_of_nonneg_right
    (add_le_add h₀' (mul_le_mul_of_nonneg_left h₂' (by positivity : 0 ≤ (4*Real.pi^2)⁻¹))) Real.pi_pos.le
  exact h'.trans_eq (by ring)

end WindowTree
