module

public import Chord.QuadraticCovariance

@[expose] public section

/-! The two crossings of the centered quadratic can be transported
through a strictly increasing coordinate before applying the chord comparison. -/

open MeasureTheory Set Filter

namespace Chord

theorem quadratic_covariance_nonneg_of_convex {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Ω → ℝ} {Z F : ℝ → ℝ} {lo hi a b : ℝ} {S : Set ℝ}
    (hu : ∀ᵐ x ∂μ, u x ∈ Ioo lo hi)
    (hZ : StrictMonoOn Z (Ioo lo hi)) (hZS : MapsTo Z (Ioo lo hi) S) (hF : ConvexOn ℝ S F) :
    let W (x : Ω) := (u x)^2-a*u x-b
    Integrable W μ → Integrable (fun x => W x*Z (u x)) μ →
    Integrable (fun x => W x*F (Z (u x))) μ →
    (∫ x, W x ∂μ) = 0 → (∫ x, W x*Z (u x) ∂μ) = 0 →
    0 ≤ ∫ x, W x*F (Z (u x)) ∂μ := by
  intro W hW hWZ hWF h₀ h₁
  by_cases hz : ∀ᵐ x ∂μ, W x = 0
  · exact integral_nonneg_of_ae (hz.mono (fun x h => by simp [h]))
  obtain ⟨l,r,hl,hr,hlr,hfac⟩ := quadratic_covariance_roots hu hZ hW hWZ h₀ h₁ hz
  refine weighted_convex_comparison_two_crossings
    (u := fun x => Z (u x)) hF (hZS hl) (hZS hr) (hZ hl hr hlr)
    (hu.mono (fun _ hx => hZS hx)) hW hWZ hWF h₀ h₁ ?_
  filter_upwards [hu] with x hx
  have strict : ∀ y ∈ Ioo lo hi, ∀ z ∈ Ioo lo hi, Z y < Z z → y < z := by
    intro y hy z hz hyz
    exact lt_of_not_ge (fun h => hyz.not_ge (hZ.monotoneOn hz hy h))
  have weak : ∀ y ∈ Ioo lo hi, ∀ z ∈ Ioo lo hi, Z y ≤ Z z → y ≤ z := by
    intro y hy z hz hyz
    exact le_of_not_gt (fun h => (hZ hz hy h).not_ge hyz)
  rw [show W x = (u x-l)*(u x-r) from hfac x]
  refine ⟨?_,?_,?_⟩
  · intro h
    have h' := strict _ hx _ hl h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h'.le) (sub_nonpos.mpr (h'.trans hlr).le)
  · intro h k
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (weak _ hl _ hx h))
      (sub_nonpos.mpr (weak _ hx _ hr k))
  · intro h
    have h' := strict _ hr _ hx h
    exact mul_nonneg (sub_nonneg.mpr (hlr.trans h').le) (sub_nonneg.mpr h'.le)

end Chord
