module

public import Joined.Tree.CurvatureDerivativeSeries
public import Joined.Tree.CurvatureKernelInverse

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

/-- Gaussian inversion of a smooth even test. Derivatives of order at
least two are given by the differentiated Neumann series, with the
same uniform factor two at each order. -/
theorem gaussianCurvatureKernelInverse_smooth (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (f : ℕ → ℝ →ᵇ ℝ) (he₀ : ∀ x, f 0 (-x) = f 0 x) (he₂ : ∀ x, f 2 (-x) = f 2 x)
    (hf : ∀ i x, HasDerivAt (f i) (f (i+1) x) x) :
    ∃ (g g₁ : ℝ → ℝ) (gD : ℕ → ℝ →ᵇ ℝ),
      (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (gD 2 x) x) ∧
      (∀ i ≥ 2, ∀ x, HasDerivAt (gD i) (gD (i+1) x) x) ∧
      (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
      (∀ x, ‖g x‖ ≤ 2*‖f 2‖*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 2*‖f 2‖*‖x‖) ∧
      (∀ i ≥ 2, ‖gD i‖ ≤ 2*‖f i‖) ∧
      ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
        2*gaussianCurvatureAverage v ((1-a)/2) g x =
        f 0 x - ∫ y, f 0 y ∂gaussianReal 0 v := by
  obtain ⟨g,g₁,g₂,hg,hg₁,hdEven,hdMean,hGrow,hGrow₁,_,h₂,hInv⟩ :=
    gaussianCurvatureKernelInverse v a ha ha' (f 0) (f 1) (f 2) he₀ he₂ (hf 0) (hf 1)
  let gD (i : ℕ) := signedCurvatureSeries v a i (f i)
  have h : g₂ = gD 2 := by
    apply signedCurvatureSeries_unique v a ha ha' 2 (by decide) (f 2) g₂
    ext x
    simpa [signedCurvatureOp, gaussianCurvatureOp_apply] using h₂ x
  refine ⟨g,g₁,gD,hg,?_,?_,hdEven,hdMean,hGrow,hGrow₁,?_,hInv⟩
  · intro x
    rw [← h]
    exact hg₁ x
  · exact fun i hi x => signedCurvatureSeries_hasDerivAt v a ha ha' i hi (f i) (f (i+1)) (hf i) x
  · exact fun i hi => signedCurvatureSeries_norm v a ha ha' i hi (f i)

end WindowTree
