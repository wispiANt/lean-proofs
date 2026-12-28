module

public import Chord.ChordCurvatureCovariance

@[expose] public section

/-! Add the centered integration-by-parts identities. The only constant
term drops out because this coordinate has zero mean. -/

open MeasureTheory

namespace Chord

theorem curvature_Q_from_integral_parts {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s M U₁ U₂ K₁ K₂ : ℝ → ℝ} {C b : ℝ}
    (hM : Integrable M μ) (hU₁ : Integrable U₁ μ) (hU₂ : Integrable U₂ μ)
    (hK₁ : Integrable K₁ μ) (hK₂ : Integrable K₂ μ)
    (hs : Integrable s μ)
    (hzero : ∫ a, s a ∂μ = 0)
    (h₁ : ∫ a, U₁ a ∂μ = 0) (h₂ : ∫ a, U₂ a ∂μ = 0)
    (he : ∀ᵐ a ∂μ, C*M a+U₁ a+U₂ a = K₁ a+K₂ a+b*s a) :
    C*(∫ a, M a ∂μ) = (∫ a, K₁ a ∂μ)+(∫ a, K₂ a ∂μ) := by
  have hL : ∫ a, C*M a+U₁ a+U₂ a ∂μ = C*(∫ a, M a ∂μ) := by
    have h := integral_add ((hM.const_mul C).add hU₁) hU₂
    change (∫ a, C*M a+U₁ a+U₂ a ∂μ) = _ at h
    rw [h]
    change ((∫ a, C*M a+U₁ a ∂μ)+(∫ a, U₂ a ∂μ)) = _
    rw [integral_add (hM.const_mul C) hU₁,integral_const_mul,h₁,h₂,add_zero,add_zero]
  have hR : ∫ a, K₁ a+K₂ a+b*s a ∂μ = (∫ a, K₁ a ∂μ)+(∫ a, K₂ a ∂μ) := by
    have h := integral_add (hK₁.add hK₂) (hs.const_mul b)
    change (∫ a, K₁ a+K₂ a+b*s a ∂μ) = _ at h
    rw [h]
    change ((∫ a, K₁ a+K₂ a ∂μ)+(∫ a, b*s a ∂μ)) = _
    rw [integral_add hK₁ hK₂,integral_const_mul,hzero,mul_zero,add_zero]
  exact hL.symm.trans ((integral_congr_ae he).trans hR)

end Chord
