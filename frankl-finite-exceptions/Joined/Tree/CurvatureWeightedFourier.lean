module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Joined.Tree.CurvatureUniformFourierBound

@[expose] public section

open Filter MeasureTheory
open scoped FourierTransform

namespace WindowTree

/-- The Fourier transform with quadratic frequency weight is integrable
and can be bounded using the ordinary Fourier norms of the weight
and its second derivative. -/
theorem curvature_quadratic_fourier (f : ℝ → ℂ) (hf : ContDiff ℝ 4 f)
    (hs : HasCompactSupport f) :
    Integrable (fun x => (1+x^2)*‖𝓕 f x‖) ∧
      (∫ x, (1+x^2)*‖𝓕 f x‖) =
        (∫ x, ‖𝓕 f x‖)+(4*Real.pi^2)⁻¹*(∫ x, ‖𝓕 (iteratedDeriv 2 f) x‖) := by
  have hsup (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hI (k : ℕ) (hk : k ≤ 4) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hsup k)
  have h₂ : ContDiff ℝ 2 (iteratedDeriv 2 f) := by
    have h₁ : ContDiff ℝ 3 (deriv f) := hf.deriv'
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (h₁.deriv' : ContDiff ℝ 2 (deriv (deriv f)))
  have hF := curvature_compact_fourier f (hf.of_le (by norm_num)) hs
  have hF₂ := curvature_compact_fourier (iteratedDeriv 2 f) h₂ (hsup 2)
  have hform := Real.fourier_iteratedDeriv (n := 2) hf (fun k hk => hI k (by exact_mod_cast hk)) (by norm_num)
  have he (x : ℝ) : ‖𝓕 (iteratedDeriv 2 f) x‖ = (4*Real.pi^2)*x^2*‖𝓕 f x‖ := by
    rw [hform]
    simp only [norm_smul,norm_pow,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),Complex.norm_ofNat,sq_abs,mul_one]
    rw [mul_pow,sq_abs]
    ring
  have hv (x : ℝ) : (1+x^2)*‖𝓕 f x‖ =
        ‖𝓕 f x‖+(4*Real.pi^2)⁻¹*‖𝓕 (iteratedDeriv 2 f) x‖ := by
    rw [he]
    field_simp [Real.pi_ne_zero]
    <;> ring
  simp_rw [hv]
  exact ⟨hF.norm.add (hF₂.norm.const_mul _),
    by rw [integral_add hF.norm (hF₂.norm.const_mul _),integral_const_mul]⟩

end WindowTree
