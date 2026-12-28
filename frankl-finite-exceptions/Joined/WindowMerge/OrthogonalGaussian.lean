module

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Joined.WindowMerge.DisjointScoreJointLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology

namespace WindowMerge

noncomputable section

/-- Orthogonal projections of a standard Gaussian are independent,
with variances given by the squared lengths of their coefficient
vectors. -/
theorem standard_gaussian_orthogonal_pair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a b : E) (hab : inner ℝ a b = 0) :
    (stdGaussian E).map (fun x => (inner ℝ a x,inner ℝ b x)) =
      (gaussianReal 0 (‖a‖^2).toNNReal).prod (gaussianReal 0 (‖b‖^2).toNNReal) := by
  let μ := stdGaussian E
  let A := innerSL ℝ a
  let B := innerSL ℝ b
  have hGaussian : HasGaussianLaw (fun x => (A x,B x)) μ := by
    exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map (A.prod B)
  have hc := covarianceBilin_apply_eq_cov (μ := μ) (IsGaussian.memLp_id (stdGaussian E) 2 (by simp)) a b
  rw [covarianceBilin_stdGaussian] at hc
  have hCov : covariance (fun x => A x) (fun x => B x) μ = 0 := hc.symm.trans hab
  have hind := hGaussian.indepFun_of_covariance_eq_zero hCov
  have hA : μ.map A = gaussianReal 0 (‖a‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    simp [A]
  have hB : μ.map B = gaussianReal 0 (‖b‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    simp [B]
  exact (hind.map_prod_eq_prod_map_map A.continuous.measurable.aemeasurable
    B.continuous.measurable.aemeasurable).trans (congrArg₂ Measure.prod hA hB)

/-- The fixed disjoint-row law converges jointly after projection
onto any pair of orthogonal coefficient vectors. Choosing
disjoint row indicators gives the two aggregate child scores. -/
theorem disjoint_row_scores_orthogonal_limit
    (q : ℕ) (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 1 < N k) (hd : ∀ k, 0 < d k)
    (hv : ∀ k, Window.Centered (v k))
    (hnorm : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2)/((N k:ℝ)-1) = 1)
    (hratio : Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0))
    (hmax : Tendsto (fun k => Window.maxAbs (v k)) atTop (𝓝 0))
    (a b : EuclideanSpace ℝ (Fin q)) (hab : inner ℝ a b = 0) :
    Tendsto (fun k => (disjointScoreLaw (hqd k) (v k)).map (fun x => (inner ℝ a x,inner ℝ b x)))
      atTop (𝓝 (⟨(gaussianReal 0 (‖a‖^2).toNNReal).prod (gaussianReal 0 (‖b‖^2).toNNReal),
        inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  let F (x : EuclideanSpace ℝ (Fin q)) := (inner ℝ a x,inner ℝ b x)
  let g : ProbabilityMeasure (EuclideanSpace ℝ (Fin q)) := ⟨stdGaussian _,inferInstance⟩
  have hF : Continuous F := (continuous_const.inner continuous_id).prodMk
    (continuous_const.inner continuous_id)
  have h := ((ProbabilityMeasure.continuous_map hF).tendsto g).comp
    (disjoint_row_score_joint_limit q N d v hqd hN hd hv hnorm hratio hmax)
  have he : g.map F = (⟨(gaussianReal 0 (‖a‖^2).toNNReal).prod (gaussianReal 0 (‖b‖^2).toNNReal),
    inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact standard_gaussian_orthogonal_pair a b hab
  simpa only [Function.comp_def,he] using h

end
end WindowMerge
