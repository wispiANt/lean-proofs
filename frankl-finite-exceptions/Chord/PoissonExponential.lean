module

public import Chord.PoissonExponentialLimit

@[expose] public section

/-! The exponential formula for the Poisson sum holds at every real
argument, including intensities with infinite total mass. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

open PoissonApproximation

theorem poissonSum_exponential {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s*x)) P ∧
      (∫ x, Real.exp (s*x) ∂P) = Real.exp (c*∫ w, Real.exp (s*w)-1 ∂ν) := by
  rcases le_or_gt s 0 with hs₀ | hs₀
  · have h := hP.2.2 (-s) (neg_nonneg.mpr hs₀)
    refine ⟨?_,by simpa only [id_eq,neg_neg] using h⟩
    apply (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
    simpa only [id_eq] using hP.2.1.mono fun x hx =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs₀ hx)
  · let (n : ℕ) := trialLaw_prob hc hν n
    let (n : ℕ) : IsProbabilityMeasure (approx c ν n) := iidSumLaw_isProbability _ _
    have hApr (n : ℕ) : ∀ᵐ x ∂approx c ν n, 0 ≤ x :=
      iidSumLaw_nonneg _ ((trialLaw_support c hs n).mono fun _ h => h.1)
    have hL (k : ℕ) : Tendsto (fun n => laplace (approx c ν n) k) atTop (𝓝 (laplace P k)) := by
      have he := hP.2.2 (k : ℝ) (Nat.cast_nonneg k)
      change laplace P k = _ at he
      rw [he]
      exact laplace_approx_tendsto hc hν hs (Nat.cast_nonneg k)
    have ht := exponential_approx_tendsto hc hν hs (2*s)
    have hB := ht.eventually (Iio_mem_nhds (lt_add_one
      (Real.exp (c*∫ w, Real.exp ((2*s)*w)-1 ∂ν))))
    exact exponential_of_laplace_tendsto hP.2.1 hApr hL hs₀
      (approx_integrable_exponential hc hν hs s) (approx_integrable_exponential hc hν hs (2*s))
      (exponential_approx_tendsto hc hν hs s) (hB.mono fun _ hn => hn.le)

end Chord
