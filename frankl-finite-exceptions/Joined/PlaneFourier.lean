module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Joined.FourierMoment

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace Window.Pairs
noncomputable section

set_option maxHeartbeats 600000 in
/-- Move the strip calculation from the product norm to the Euclidean
plane for §32.4. The identity on coordinates has derivative norm at most
one and preserves Lebesgue measure. -/
theorem plane_fourier_second_moment (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 6 f)
    (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ i ≤ 6, Integrable (iteratedFDeriv ℝ i f) (volume.prod volume))
    (hJ : ∑ i ∈ Finset.range 7, ∫ p, ‖iteratedFDeriv ℝ i f p‖ ∂(volume.prod volume) ≤ C) :
    let g := fun p : WithLp 2 (ℝ × ℝ) => f (WithLp.ofLp p)
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) * ‖𝓕 g ξ‖) ∧
    (∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖𝓕 g ξ‖) ≤
      (8 * (1 + 2 ^ (6 : ℕ)) * C) *
        (∫ ξ : WithLp 2 (ℝ × ℝ), ((1 + ‖ξ‖ ^ 2) ^ (2 : ℕ))⁻¹) ∧
    (∀ p, 𝓕⁻ (𝓕 g) p = g p) := by
  intro g
  let V := WithLp 2 (ℝ × ℝ)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let L : V →L[ℝ] ℝ × ℝ := e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro p
    rw [one_mul, Prod.norm_def]
    exact max_le (WithLp.norm_fst_le ℝ p) (WithLp.norm_snd_le ℝ p)
  have Hg : g = f ∘ L := rfl
  have hgc : ContDiff ℝ 6 g := by rw [Hg]; exact hf.comp L.contDiff
  have H (i : ℕ) (h : i ≤ 6) (p : V) :
      ‖iteratedFDeriv ℝ i g p‖ ≤ ‖iteratedFDeriv ℝ i f (L p)‖ := by
    rw [Hg, L.iteratedFDeriv_comp_right hf p (by exact_mod_cast h)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simpa using mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ i f (L p)))
      (pow_le_one₀ (norm_nonneg L) hL (n := i))
  have hp : MeasurePreserving L (volume : Measure V) (volume.prod volume) :=
    WithLp.volume_preserving_ofLp ℝ ℝ
  have hg (i : ℕ) (h : i ≤ 6) : Integrable (iteratedFDeriv ℝ i g) :=
    (hp.integrable_comp_of_integrable (hi i h).norm).mono'
      (hgc.continuous_iteratedFDeriv (by exact_mod_cast h)).aestronglyMeasurable
      (Filter.Eventually.of_forall (H i h))
  have hJ' : ∑ i ∈ Finset.range 7, ∫ p, ‖iteratedFDeriv ℝ i g p‖ ≤ C := by
    refine le_trans (Finset.sum_le_sum ?_) hJ
    intro i hi'
    have hh : i ≤ 6 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi'
    have hInt := integral_mono (hg i hh).norm
      (hp.integrable_comp_of_integrable (hi i hh).norm) (H i hh)
    have hEq : (∫ p : V, ‖iteratedFDeriv ℝ i f (L p)‖) =
        ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i f p‖ ∂(volume.prod volume) :=
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ).integral_comp'
        (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ i f p‖)
    exact hInt.trans_eq hEq
  have hd : Module.finrank ℝ V ≤ 2 := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod]
    simp
  exact fourier_second_moment hd g hgc hg C hC hJ'

end
end Window.Pairs
