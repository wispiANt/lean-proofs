module

public import Joined.SmoothAllSliceSizes

@[expose] public section

open Window Finset MeasureTheory ProbabilityTheory LastTools
open scoped BigOperators

namespace Window.Pairs
noncomputable section

private theorem centered_gaussian_odd_mean (σ : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hodd : Function.Odd f) : gaussianMean σ f = 0 := by
  have hm : (gau.map fun z : ℝ => -z) = gau := by
    simpa only [gau,neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hmap := integral_map (show Measurable (fun z : ℝ => -z) by fun_prop).aemeasurable
    (show Continuous (fun z : ℝ => f (σ*z)) by fun_prop).aestronglyMeasurable
      (μ := gau)
  rw [hm] at hmap
  change (∫ z, f (σ*z) ∂gau) = (∫ z, f (σ*(-z)) ∂gau) at hmap
  have hfun : (fun z => f (σ*(-z))) = fun z => -f (σ*z) := by
    funext z
    rw [mul_neg]
    exact hodd _
  rw [hfun, integral_neg] at hmap
  unfold gaussianMean
  change (∫ z, f (σ*z) ∂gau) = 0
  linarith only [hmap]

/-- The odd-test term appearing in §32.7(a) has no Gaussian
contribution. The remaining finite error is the smooth slice error. -/
theorem odd_smooth_slice_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), k ≤ n →
      ∀ (b : Fin n → ℝ), Centered b → ∀ (f : ℝ → ℝ),
      SmoothTest f → Function.Odd f →
      |expectation (slice n k) (fun X => f (score b X))| ≤
        C * (((min k (n-k) : ℕ) : ℝ) / n * (∑ i, |b i|^3) +
          sliceVariance k (score b) / n) := by
  obtain ⟨C,hC,hSlice⟩ := smooth_normal_all_slice_sizes
  refine ⟨C,hC,?_⟩
  intro n k hk b hb f hf hodd
  have hcont : Continuous f := by
    obtain ⟨_,_,_,h⟩ := hf
    exact continuous_iff_continuousAt.mpr fun x => (h x).1.continuousAt
  simpa only [centered_gaussian_odd_mean _ f hcont hodd, sub_zero] using hSlice n k hk b hb f hf

end
end Window.Pairs
