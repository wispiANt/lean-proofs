module

public import Joined.Tree.CurvatureFourier

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace

namespace WindowTree

/-- Fourier inversion for a finite signed combination of score sums,
before any estimate on the phases is applied. -/
theorem curvature_fourier_expectation {Ω : Type*} (S : Finset Ω) (w : Ω → ℂ)
    (X Y : Ω → ℝ) (h : ℝ → ℂ)
    (hcont : Continuous h) (hint : Integrable h) (hFourier : Integrable (𝓕 h)) :
    (∑ x ∈ S, w x*h (X x+Y x)) =
      ∫ t, (∑ x ∈ S, w x*phase t (X x)*phase t (Y x)) * 𝓕 h t := by
  have hinv (z : ℝ) : h z = ∫ t, phase t z * 𝓕 h t := by
    rw [← congrFun (hcont.fourierInv_fourier_eq hint hFourier) z, Real.fourierInv_eq']
    simp only [phase, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 1
    funext x
    congr 2
    ring
  have hterm (z : ℝ) : Integrable (fun t => phase t z * 𝓕 h t) := by
    apply Integrable.mono' hFourier.norm
    · exact (show Continuous (fun t => phase t z) by unfold phase; fun_prop).aestronglyMeasurable.mul
        hFourier.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, phase_norm, one_mul]
  show (∑ x ∈ S, w x*h (X x+Y x)) =
      ∫ t, (∑ x ∈ S, w x*phase t (X x)*phase t (Y x)) * 𝓕 h t
  simp only [hinv]
  conv_lhs =>
    enter [2,x]
    rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ => (hterm (X x+Y x)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  rw [sum_mul]
  exact sum_congr rfl (fun x _ => by rw [phase_add]; ring)

/-- Transfer a frequency-dependent bound for the phase comparison
to any compact smooth test with integrable quadratic Fourier weight. -/
theorem curvature_weighted_fourier_transfer {Ω : Type*} (S : Finset Ω) (w : Ω → ℂ)
    (X Y : Ω → ℝ) (h : ℝ → ℂ) (ε : ℝ)
    (hcont : ContDiff ℝ 2 h) (hs : HasCompactSupport h)
    (hI : Integrable (fun t => (1+t^2)*‖𝓕 h t‖))
    (hp : ∀ t, ‖∑ x ∈ S, w x*phase t (X x)*phase t (Y x)‖ ≤ ε*(1+t^2)) :
    ‖∑ x ∈ S, w x*h (X x+Y x)‖ ≤ ε*(∫ t, (1+t^2)*‖𝓕 h t‖) := by
  rw [curvature_fourier_expectation S w X Y h hcont.continuous
    (hcont.continuous.integrable_of_hasCompactSupport hs) (curvature_compact_fourier h hcont hs),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hI.const_mul ε)
  filter_upwards with t
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp t) (norm_nonneg _)

end WindowTree
