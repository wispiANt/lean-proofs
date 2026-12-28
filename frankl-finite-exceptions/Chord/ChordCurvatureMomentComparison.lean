module

public import Chord.ConvexQuadraticCovariance
public import Chord.ChordCurvatureCovariance

@[expose] public section

/-! The moment comparison in the reciprocal-variance curvature
argument, expressed using centered covariances. -/

open MeasureTheory Set

namespace Chord

noncomputable def realCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) : ℝ :=
  (∫ x, f x*g x ∂μ)-(∫ x, f x ∂μ)*(∫ x, g x ∂μ)

theorem quadratic_covariance_comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} {Z F : ℝ → ℝ} {lo hi : ℝ} {S : Set ℝ}
    (hu : ∀ᵐ x ∂μ, u x ∈ Ioo lo hi) (hZ : StrictMonoOn Z (Ioo lo hi))
    (hZS : MapsTo Z (Ioo lo hi) S) (hF : ConvexOn ℝ S F)
    (huI : Integrable u μ) (hu₂ : Integrable (fun x => (u x)^2) μ)
    (hZ₀ : Integrable (fun x => Z (u x)) μ)
    (hZ₁ : Integrable (fun x => u x*Z (u x)) μ)
    (hZ₂ : Integrable (fun x => (u x)^2*Z (u x)) μ)
    (hF₀ : Integrable (fun x => F (Z (u x))) μ)
    (hF₁ : Integrable (fun x => u x*F (Z (u x))) μ)
    (hF₂ : Integrable (fun x => (u x)^2*F (Z (u x))) μ)
    (hZpos : realCovariance μ u (fun x => Z (u x)) ≠ 0) :
    let α := realCovariance μ (fun x => (u x)^2) (fun x => Z (u x))/
      realCovariance μ u (fun x => Z (u x))
    α*realCovariance μ u (fun x => F (Z (u x))) ≤
      realCovariance μ (fun x => (u x)^2) (fun x => F (Z (u x))) := by
  intro α
  let u₂ (x : Ω) := (u x)^2
  let v (x : Ω) := Z (u x)
  let w (x : Ω) := F (v x)
  let β := (∫ x, u₂ x ∂μ)-α*(∫ x, u x ∂μ)
  let Q (x : Ω) := u₂ x-α*u x-β
  have hQ : Integrable Q μ := ((hu₂.sub (huI.const_mul α)).sub (integrable_const β))
  have hI₀ : ∫ x, Q x ∂μ = 0 := by
    change (∫ x, (u₂ x-α*u x)-β ∂μ) = 0
    have h := integral_sub (hu₂.sub (huI.const_mul α)) (integrable_const β)
    change (∫ x, (u₂ x-α*u x)-β ∂μ) = (∫ x, u₂ x-α*u x ∂μ)-(∫ _, β ∂μ) at h
    rw [h]
    have h₁ := integral_sub hu₂ (huI.const_mul α)
    change (∫ x, u₂ x-α*u x ∂μ) = _ at h₁
    rw [h₁,integral_const_mul,integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hLinear {f : Ω → ℝ} (h₀ : Integrable f μ)
      (h₁ : Integrable (fun x => u x*f x) μ) (h₂ : Integrable (fun x => u₂ x*f x) μ) :
      Integrable (fun x => Q x*f x) μ ∧
      (∫ x, Q x*f x ∂μ) = realCovariance μ u₂ f-α*realCovariance μ u f := by
    have he (x : Ω) : Q x*f x = (u₂ x*f x-α*(u x*f x))-β*f x := by unfold Q; ring
    refine ⟨((h₂.sub (h₁.const_mul α)).sub (h₀.const_mul β)).congr (ae_of_all _ (fun x => (he x).symm)),?_⟩
    simp_rw [he]
    have h := integral_sub (h₂.sub (h₁.const_mul α)) (h₀.const_mul β)
    change (∫ x, u₂ x*f x-α*(u x*f x)-β*f x ∂μ) =
      (∫ x, u₂ x*f x-α*(u x*f x) ∂μ)-(∫ x, β*f x ∂μ) at h
    rw [h]
    have hsub := integral_sub h₂ (h₁.const_mul α)
    change (∫ x, u₂ x*f x-α*(u x*f x) ∂μ) = _ at hsub
    rw [hsub,integral_const_mul,integral_const_mul]
    unfold realCovariance β
    ring
  obtain ⟨hQZ,hIZ⟩ := hLinear hZ₀ hZ₁ hZ₂
  obtain ⟨hQF,hIF⟩ := hLinear hF₀ hF₁ hF₂
  have hI₁ : ∫ x, Q x*v x ∂μ = 0 := by
    rw [hIZ,show α = realCovariance μ u₂ v/realCovariance μ u v from rfl,
      div_mul_cancel₀ _ hZpos,sub_self]
  have h := quadratic_covariance_nonneg_of_convex (a := α) (b := β)
    hu hZ hZS hF hQ hQZ hQF hI₀ hI₁
  change 0 ≤ ∫ x, Q x*w x ∂μ at h
  rw [hIF] at h
  exact sub_nonneg.mp h

end Chord
