module

public import Mathlib.Tactic
public import Joined.SmoothAllSliceSizes

@[expose] public section

open Finset Window MeasureTheory LastTools
open scoped NNReal BigOperators

namespace Window.Pairs
noncomputable section

theorem translated_smooth_test (f : ℝ → ℝ) (h : SmoothTest f) (a : ℝ) :
    SmoothTest (fun x => f (a+x)) := by
  obtain ⟨f₁,f₂,f₃,hf⟩ := h
  refine ⟨fun x => f₁ (a+x), fun x => f₂ (a+x), fun x => f₃ (a+x), ?_⟩
  intro x
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf (a+x)
  have hs : HasDerivAt (fun x : ℝ => a+x) 1 x := (hasDerivAt_id x).const_add a
  refine ⟨?_, ?_, ?_, h₄, h₅⟩
  · simpa only [Function.comp_def,mul_one] using h₁.comp x hs
  · simpa only [Function.comp_def,mul_one] using h₂.comp x hs
  · simpa only [Function.comp_def,mul_one] using h₃.comp x hs

theorem gaussian_shift_le (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (σ μ ν : ℝ) :
    |gaussianMean σ (fun x => f (μ+x)) - gaussianMean σ (fun x => f (ν+x))| ≤ |μ-ν| := by
  let D := |f 0|+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hg (x : ℝ) : |f x| ≤ D*(1+|x|)^1 := by
    have hl := hf.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,sub_zero] at hl
    have he := abs_add_le (f x-f 0) (f 0)
    rw [sub_add_cancel] at he
    simp only [D,pow_one]
    nlinarith only [hl, he, abs_nonneg (f 0), mul_nonneg (abs_nonneg (f 0)) (abs_nonneg x)]
  have hi (a : ℝ) : Integrable (fun x => f (a+σ*x)) gau :=
    integrable_growth (hf.continuous.comp (by fun_prop)) (growth_affine hD hg a σ)
  change |(∫ x, f (μ+σ*x) ∂gau) - (∫ x, f (ν+σ*x) ∂gau)| ≤ _
  rw [← integral_sub (hi μ) (hi ν), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const (μ := gau) _) (Filter.Eventually.of_forall
    (fun x => by
      have hh := hf.dist_le_mul (μ+σ*x) (ν+σ*x)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show μ+σ*x-(ν+σ*x) = μ-ν by ring] at hh
      simpa only [Real.norm_eq_abs] using hh)) |>.trans_eq (by simp)

/-- The finite smooth-test comparison after changing the conditional
mean and variance, with the absolute parameter differences of §32.6a. -/
theorem conditional_smooth_test_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), k ≤ n →
      ∀ (b : Fin n → ℝ), Centered b →
      ∀ (f : ℝ → ℝ), SmoothTest f → LipschitzWith 1 f →
      ∀ μ ν τ : ℝ, 0 ≤ τ →
        let V := sliceVariance k (score b)
        |expectation (slice n k) (fun X => f (μ+score b X)) -
          gaussianMean τ (fun x => f (ν+x))| ≤
          C * (((min k (n-k) : ℕ) : ℝ) / n * (∑ i, |b i|^3) + V/n) +
            |μ-ν| + |V-τ^2|/2 := by
  obtain ⟨C,hC,hSlice⟩ := smooth_normal_all_slice_sizes
  obtain ⟨_,_,_,_,hVar⟩ := WindowCompare.smooth_normal
  refine ⟨C,hC,?_⟩
  intro n k hk b hb f hf hLip μ ν τ hτ V
  let σ := Real.sqrt V
  let E := expectation (slice n k) (fun X => f (μ+score b X))
  let Gμ := gaussianMean σ (fun x => f (μ+x))
  let Gν := gaussianMean σ (fun x => f (ν+x))
  let Gτ := gaussianMean τ (fun x => f (ν+x))
  have hV : 0 ≤ V := by dsimp [V,sliceVariance,expectation]; positivity
  have h₁ := hSlice n k hk b hb (fun x => f (μ+x)) (translated_smooth_test f hf μ)
  have h₂ := gaussian_shift_le f hLip σ μ ν
  have h₃ := hVar σ τ (Real.sqrt_nonneg _) hτ (fun x => f (ν+x)) (translated_smooth_test f hf ν)
  have hsq : σ^2 = V := Real.sq_sqrt hV
  rw [hsq] at h₃
  change |E-Gτ| ≤ _
  exact ((abs_sub_le E Gμ Gτ).trans
    (add_le_add le_rfl (abs_sub_le Gμ Gν Gτ))).trans (by linarith only [h₁,h₂,h₃])

end
end Window.Pairs
