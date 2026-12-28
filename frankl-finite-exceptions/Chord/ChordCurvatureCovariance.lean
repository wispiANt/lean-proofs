module

public import Chord.TiltCovariance
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Set MeasureTheory

namespace Chord

theorem integral_centered_coordinate_mul_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    {F : ℝ → ℝ} (hF : MonotoneOn F S)
    (hi : Integrable F μ) (hx : Integrable id μ) (hix : Integrable (fun t => t*F t) μ) :
    0 ≤ ∫ t, (t-(∫ x, x ∂μ))*F t ∂μ := by
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hx₁ : Integrable (fun x : ℝ => x*1) μ := by simpa only [mul_one] using (show Integrable (fun x : ℝ => x) μ from hx)
  have h := integral_ordered_pair_covariance μ F (fun _ => 1) hi hOne hix hx₁
  simp only [mul_one,integral_const,probReal_univ,one_smul,one_mul] at h
  have hOrdered : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hp : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S ∧ p.2 ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ∈ S ∧ p.2 ∈ S)
      ((hS.preimage measurable_fst).inter (hS.preimage measurable_snd))).mpr
    exact hs.mono (fun _ h₁ => hs.mono (fun _ h₂ => ⟨h₁,h₂⟩))
  have hpos : 0 ≤ ∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*(F p.1-F p.2) ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem hOrdered] with p hpp hord
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hord)) (sub_nonneg.mpr (hF hpp.2 hpp.1 (le_of_lt hord)))
  have he (t : ℝ) : (t-(∫ x, x ∂μ))*F t = t*F t-(∫ x, x ∂μ)*F t := by ring
  simp_rw [he]
  rw [integral_sub hix (hi.const_mul _),integral_const_mul,mul_comm (∫ x, x ∂μ),h]
  exact hpos

theorem curvature_covariance_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K₁ K₂ : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (h₁ : ∀ x ∈ S, 0 ≤ K₁ x) (h₂ : MonotoneOn K₂ S)
    (hi : Integrable K₂ μ) (hx : Integrable id μ) (hix : Integrable (fun t => t*K₂ t) μ)
    {Q w : ℝ} (hw : 0 < w)
    (hQ : w*Q = (∫ x, K₁ x ∂μ)+(∫ t, (t-(∫ x, x ∂μ))*K₂ t ∂μ)) :
    0 ≤ Q := by
  rw [← mul_nonneg_iff_of_pos_left hw,hQ]
  exact add_nonneg (integral_nonneg_of_ae (hs.mono h₁))
    (integral_centered_coordinate_mul_nonneg hS hs h₂ hi hx hix)

end Chord
