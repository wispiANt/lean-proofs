module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Joined.WindowMerge.MeasuredCutoffLayer

@[expose] public section

/-! Absolute moments of a clipped cutoff from its two tails. -/

open MeasureTheory Set
namespace WindowHomogeneous
open WindowMerge
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem tail_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℝ) :
    Measurable (measuredCutoffTail μ T) :=
  (show Antitone (measuredCutoffTail μ T) from fun _ _ h =>
    measureReal_mono fun _ hx => h.trans hx).measurable

theorem mul_tail_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Measurable g) (s u : ℝ) :
    IntervalIntegrable (fun z => f z*measuredCutoffTail μ T (g z)) volume s u := by
  refine IntervalIntegrable.mono_fun (hf.intervalIntegrable s u)
    (hf.measurable.mul ((tail_measurable μ T).comp hg)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  simp only [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (show 0 ≤ measuredCutoffTail μ T (g z) from measureReal_nonneg)]
  exact measureReal_le_one

/-- `E|T|^h = ∫₀ˣ h z^{h-1} (P(T ≥ z)+1-P(T ≥ -z)) dz`. -/
theorem abs_moment (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : Measurable T)
    {x h : ℝ} (hx : 0 ≤ x) (hh : 1 < h) (hc : ∀ᵐ ω ∂μ, T ω ∈ Icc (-x) x) :
    ∫ ω, |T ω|^h ∂μ = ∫ z in (0:ℝ)..x, h*z^(h-1)*
      (measuredCutoffTail μ T z+(1-measuredCutoffTail μ T (-z))) := by
  set p := measuredCutoffTail μ T with hp
  have c₁ : Continuous fun z : ℝ => h*(max z 0)^(h-1) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ => Or.inr (by linarith))
  have c₂ : Continuous fun z : ℝ => h*(max (-z) 0)^(h-1) := c₁.comp continuous_neg
  let ψ : ℝ → ℝ := fun z => h*(max z 0)^(h-1)-h*(max (-z) 0)^(h-1)
  have hψ : Continuous ψ := c₁.sub c₂
  have hd (z : ℝ) : HasDerivAt (fun z : ℝ => |z|^h) (ψ z) z := by
    have h₀ := hasDerivAt_abs_rpow z hh
    convert h₀ using 1
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have h₁ : 0 < -z := by linarith
      simp only [ψ,max_eq_right hz.le,max_eq_left h₁.le,abs_of_neg hz]
      rw [Real.zero_rpow (by linarith),show h-1 = (h-2)+1 by ring,Real.rpow_add h₁,Real.rpow_one]
      ring
    · simp [ψ]
    · have h₁ : -z ≤ 0 := by linarith
      simp only [ψ,max_eq_left hz.le,max_eq_right h₁,abs_of_pos hz]
      rw [Real.zero_rpow (by linarith),show h-1 = (h-2)+1 by ring,Real.rpow_add hz,Real.rpow_one]
      ring
  have hl := measured_cutoff_layer μ T hT (-x) x (by linarith) hc (fun z => |z|^h) ψ
    (hψ.intervalIntegrable _ _) (fun z _ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
        (hψ.intervalIntegrable _ _)]
      ring)
  rw [hl]
  have hx' : |-x|^h = ∫ z in (0:ℝ)..x, ψ z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hψ.intervalIntegrable _ _),abs_neg,abs_zero,Real.zero_rpow (by linarith),sub_zero]
  have i₁ : IntervalIntegrable (fun z => ψ z*p z) volume (-x) 0 :=
    mul_tail_integrable μ T hψ measurable_id (-x) 0
  have i₂ : IntervalIntegrable (fun z => ψ z*p z) volume 0 x :=
    mul_tail_integrable μ T hψ measurable_id 0 x
  have i₃ : IntervalIntegrable (fun z => ψ z*p (-z)) volume 0 x :=
    mul_tail_integrable μ T hψ measurable_neg 0 x
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,hx']
  have h₁ : ∫ z in (-x)..0, ψ z*p z = -∫ z in (0:ℝ)..x, ψ z*p (-z) := by
    have h₀ := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun z => ψ z*p z
    rw [neg_zero] at h₀
    rw [← h₀,← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [ψ,neg_neg]; ring
  rw [h₁]
  have h₂ : ∫ z in (0:ℝ)..x, h*z^(h-1)*(p z+(1-p (-z))) =
      ∫ z in (0:ℝ)..x, (ψ z+ψ z*p z-ψ z*p (-z)) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hx] at hz
    have h₃ : ψ z = h*z^(h-1) := by
      simp only [ψ,max_eq_left hz.1,max_eq_right (neg_nonpos.mpr hz.1)]
      rw [Real.zero_rpow (by linarith)]; ring
    simp only [h₃]; ring
  rw [h₂,intervalIntegral.integral_sub ((hψ.intervalIntegrable _ _).add i₂) i₃,
    intervalIntegral.integral_add (hψ.intervalIntegrable _ _) i₂]
  ring

theorem rpow_integral {x h : ℝ} (hh : 1 < h) (D : ℝ) :
    ∫ z in (0:ℝ)..x, h*z^(h-1)*D = x^h*D := by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow (by linarith)]
  field_simp
  ring

/-- Two tails that differ by at most `δ` have moments that differ by at most `2δx^h`. -/
theorem abs_moment_compare (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → ℝ}
    (hT : Measurable T) {x h δ : ℝ} (hx : 0 ≤ x) (hh : 1 < h)
    (hc : ∀ᵐ ω ∂μ, T ω ∈ Icc (-x) x) {p : ℝ → ℝ} (hp : Continuous p)
    (hd : ∀ z ∈ Ioc (-x) x, |measuredCutoffTail μ T z-p z| ≤ δ) :
    |(∫ ω, |T ω|^h ∂μ)-∫ z in (0:ℝ)..x, h*z^(h-1)*(p z+(1-p (-z)))| ≤ x^h*(2*δ) := by
  have c₀ : Continuous fun z : ℝ => h*z^(h-1) :=
    continuous_const.mul (Real.continuous_rpow_const (by linarith))
  have i₁ : IntervalIntegrable (fun z => h*z^(h-1)*
      (measuredCutoffTail μ T z+(1-measuredCutoffTail μ T (-z)))) volume 0 x := by
    have h₀ := mul_tail_integrable μ T c₀ measurable_id 0 x
    have h₁ := mul_tail_integrable μ T c₀ measurable_neg 0 x
    refine ((h₀.add (c₀.intervalIntegrable 0 x)).sub h₁).congr fun z _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,id]; ring
  have i₂ : IntervalIntegrable (fun z => h*z^(h-1)*(p z+(1-p (-z)))) volume 0 x :=
    (c₀.mul (hp.add (continuous_const.sub (hp.comp continuous_neg)))).intervalIntegrable _ _
  rw [abs_moment μ hT hx hh hc,← intervalIntegral.integral_sub i₁ i₂,← rpow_integral hh (2*δ)]
  refine (Real.norm_eq_abs _).symm.le.trans (intervalIntegral.norm_integral_le_of_norm_le hx ?_
    ((c₀.mul continuous_const).intervalIntegrable _ _))
  filter_upwards [Measure.ae_ne volume x] with z hz hz'
  have h₁ := hd z ⟨by linarith [hz'.1],hz'.2⟩
  have h₂ := hd (-z) ⟨by linarith [lt_of_le_of_ne hz'.2 hz],by linarith [hz'.1]⟩
  have h₃ : 0 ≤ h*z^(h-1) := mul_nonneg (by linarith) (Real.rpow_nonneg hz'.1.le _)
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg h₃]
  refine mul_le_mul_of_nonneg_left ?_ h₃
  rw [Real.norm_eq_abs,abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end
end WindowHomogeneous
