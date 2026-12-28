module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Joined.WindowMerge.MeasuredCutoffLayer

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

/-- The clipped weighted tail integral equals the centered positive
power of the score, divided by its exponent. -/
theorem measured_centered_upper_tail_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m R p : ℝ) (hR : 0 ≤ R) (hp : 0 < p)
    (hXupper : ∀ᵐ x ∂μ, X x ≤ m+R) :
    (∫ z in 0..R, z^(p-1)*measuredCutoffTail μ X (m+z)) =
      (∫ x, (max (X x-m) 0)^p ∂μ)/p := by
  let Y (x : Ω) := max (X x-m) 0
  have hY : Measurable Y := (hX.sub_const _).max measurable_const
  have hclip : ∀ᵐ x ∂μ, Y x ∈ Icc 0 R := by
    filter_upwards [hXupper] with x hx
    exact ⟨le_max_right _ _,max_le (by linarith) hR⟩
  let ψ (z : ℝ) := p*z^(p-1)
  have hI : IntervalIntegrable ψ volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul _
  have hprim (z : ℝ) (hz : z ∈ Icc 0 R) : z^p = (0:ℝ)^p + ∫ s in 0..z, ψ s := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < p-1)),
      show p-1+1=p by ring,Real.zero_rpow hp.ne',sub_zero,zero_add,mul_div_cancel₀ _ hp.ne']
  have he := measured_cutoff_layer μ Y hY 0 R hR hclip (fun x => x^p) ψ hI hprim
  rw [Real.zero_rpow hp.ne',zero_add] at he
  have htail (z : ℝ) (hz : z ∈ Ioc 0 R) :
      measuredCutoffTail μ Y z = measuredCutoffTail μ X (m+z) := by
    unfold measuredCutoffTail
    congr 1
    ext x
    change z ≤ max (X x-m) 0 ↔ m+z ≤ X x
    rw [le_max_iff,or_iff_left (not_le_of_gt hz.1),le_sub_iff_add_le,add_comm]
  have hEq : (∫ z in 0..R, z^(p-1)*measuredCutoffTail μ Y z) =
      ∫ z in 0..R, z^(p-1)*measuredCutoffTail μ X (m+z) := by
    simp_rw [intervalIntegral.integral_of_le hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change z^(p-1)*measuredCutoffTail μ Y z = _
    rw [htail z hz]
  simp only [ψ,mul_assoc] at he
  rw [intervalIntegral.integral_const_mul,hEq] at he
  exact (eq_div_iff hp.ne').2 (by linarith only [he,mul_comm p (∫ z in 0..R, z^(p-1)*measuredCutoffTail μ X (m+z))])

end
end WindowMerge
