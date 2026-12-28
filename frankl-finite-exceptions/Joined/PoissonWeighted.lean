module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Monotonicity of the weighted derivative integrals in (5.4). -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Diffuse

private theorem weightedDerivative_eq {W W' K K' : ℝ → ℝ}
    (hW : ∀ y ∈ Ioi 0, HasDerivAt W (W' y) y)
    (hK : ∀ y ∈ Ioi 0, HasDerivAt K (K' y) y)
    (h₁ : IntegrableOn (fun y => W y * K' y) (Ioi 0))
    (h₂ : IntegrableOn (fun y => W' y * K y) (Ioi 0))
    (hzero : Tendsto (fun y => W y * K y) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun y => W y * K y) atTop (𝓝 0)) :
    (∫ y in Ioi (0 : ℝ), W y * K' y) = ∫ y in Ioi (0 : ℝ), -W' y * K y := by
  rw [show (fun y => -W' y * K y) = fun y => -(W' y * K y) by simp, integral_neg]
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul hW hK h₁ h₂ hzero htop

/-- For a decreasing weight, the weighted integral of the derivative increases
with the primitive, with a strict comparison when the primitives are strictly
ordered and the weight derivative is strictly negative. -/
theorem poisson_weighted_derivative_mono {W W' K K' J J' : ℝ → ℝ}
    (hW : ∀ y ∈ Ioi 0, HasDerivAt W (W' y) y)
    (hK : ∀ y ∈ Ioi 0, HasDerivAt K (K' y) y)
    (hJ : ∀ y ∈ Ioi 0, HasDerivAt J (J' y) y)
    (hK₁ : IntegrableOn (fun y => W y * K' y) (Ioi 0))
    (hK₂ : IntegrableOn (fun y => W' y * K y) (Ioi 0))
    (hJ₁ : IntegrableOn (fun y => W y * J' y) (Ioi 0))
    (hJ₂ : IntegrableOn (fun y => W' y * J y) (Ioi 0))
    (hKzero : Tendsto (fun y => W y * K y) (𝓝[>] 0) (𝓝 0))
    (hJzero : Tendsto (fun y => W y * J y) (𝓝[>] 0) (𝓝 0))
    (hKtop : Tendsto (fun y => W y * K y) atTop (𝓝 0))
    (hJtop : Tendsto (fun y => W y * J y) atTop (𝓝 0))
    (hneg : ∀ y ∈ Ioi 0, W' y < 0) (hcomp : ∀ y ∈ Ioi 0, K y ≤ J y) :
    (∫ y in Ioi (0 : ℝ), W y * K' y) ≤ (∫ y in Ioi (0 : ℝ), W y * J' y) ∧
      ((∀ y ∈ Ioi 0, K y < J y) →
        (∫ y in Ioi (0 : ℝ), W y * K' y) < ∫ y in Ioi (0 : ℝ), W y * J' y) := by
  rw [weightedDerivative_eq hW hK hK₁ hK₂ hKzero hKtop,
    weightedDerivative_eq hW hJ hJ₁ hJ₂ hJzero hJtop]
  have hiK : IntegrableOn (fun y => -W' y * K y) (Ioi 0) := by
    simpa only [neg_mul] using (show IntegrableOn (fun y => -(W' y * K y)) (Ioi 0) from hK₂.neg)
  have hiJ : IntegrableOn (fun y => -W' y * J y) (Ioi 0) := by
    simpa only [neg_mul] using (show IntegrableOn (fun y => -(W' y * J y)) (Ioi 0) from hJ₂.neg)
  refine ⟨setIntegral_mono_on hiK hiJ measurableSet_Ioi
    (fun y hy => mul_le_mul_of_nonneg_left (hcomp y hy) (neg_nonneg.mpr (hneg y hy).le)), ?_⟩
  intro hstrict
  rw [← sub_pos, ← integral_sub hiJ hiK]
  have hae : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 < (-W' y * J y) - (-W' y * K y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (hstrict y hy) (neg_pos.mpr (hneg y hy)))
  rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hy => hy.le) (hiJ.sub hiK)]
  have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun y => (-W' y * J y) - (-W' y * K y)) := by
    intro y hy
    exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hstrict y hy) (neg_pos.mpr (hneg y hy)))).ne'
  have hmass : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioi 0) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact hmass.trans_le (measure_mono hsupp)

end Diffuse
