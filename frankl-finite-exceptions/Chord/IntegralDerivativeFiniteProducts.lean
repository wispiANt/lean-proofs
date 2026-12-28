module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-! A parameter-dependent scalar times a difference of integrals. This
allows one more differentiation of the chord moments using the two
consecutive dimensions with the same denominator. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord

theorem hasDerivAt_integral_const_mul_sub_from_integral_derivatives
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : ℝ → Ω → ℝ}
    {r : ℝ → ℝ} {t r' : ℝ} {f' g' : Ω → ℝ}
    (hfI : ∀ᶠ u in 𝓝 t, Integrable (f u) μ)
    (hgI : ∀ᶠ u in 𝓝 t, Integrable (g u) μ)
    (hf' : Integrable f' μ) (hg' : Integrable g' μ)
    (hf : HasDerivAt (fun t => ∫ a, f t a ∂μ) (∫ a, f' a ∂μ) t)
    (hg : HasDerivAt (fun t => ∫ a, g t a ∂μ) (∫ a, g' a ∂μ) t)
    (hr : HasDerivAt r r' t) :
    HasDerivAt (fun t => ∫ a, r t*(f t a-g t a) ∂μ)
      (∫ a, r'*(f t a-g t a)+r t*(f' a-g' a) ∂μ) t := by
  have hsub (u : ℝ) (hfu : Integrable (f u) μ) (hgu : Integrable (g u) μ) :
      (∫ a, r u*(f u a-g u a) ∂μ) = r u*((∫ a, f u a ∂μ)-(∫ a, g u a ∂μ)) := by
    rw [integral_const_mul,integral_sub hfu hgu]
  have hAt : ∫ a, (r'*(f t a-g t a)+r t*(f' a-g' a)) ∂μ =
      r'*((∫ a, f t a ∂μ)-(∫ a, g t a ∂μ))+r t*((∫ a, f' a ∂μ)-(∫ a, g' a ∂μ)) := by
    have h₁ := hfI.self_of_nhds
    have h₂ := hgI.self_of_nhds
    let F (a : Ω) := r'*(f t a-g t a)
    let G (a : Ω) := r t*(f' a-g' a)
    have hF : Integrable F μ := (h₁.sub h₂).const_mul r'
    have hG : Integrable G μ := (hf'.sub hg').const_mul (r t)
    change (∫ a, F a+G a ∂μ) = _
    rw [integral_add hF hG]
    unfold F G
    rw [integral_const_mul,integral_const_mul,integral_sub h₁ h₂,integral_sub hf' hg']
  rw [hAt]
  exact (hr.mul (hf.sub hg)).congr_of_eventuallyEq
    ((hfI.and hgI).mono (fun u hu => hsub u hu.1 hu.2))

end Chord
