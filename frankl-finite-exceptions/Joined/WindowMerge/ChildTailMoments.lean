module

public import Joined.WindowMerge.ClipBounds
public import Joined.WindowMerge.MeasuredCapOrder

@[expose] public section

open MeasureTheory Set
open scoped Interval
namespace WindowMerge
noncomputable section

private theorem test_compare {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Γ → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (a b ε : ℝ) (hab : a ≤ b) (_hε : 0 ≤ ε)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) (hy : ∀ᵐ y ∂ν, Y y ∈ Icc a b)
    (ht : ∀ z ∈ Ioc a b, |measuredCutoffTail μ X z-measuredCutoffTail ν Y z| ≤ ε)
    (φ ψ : ℝ → ℝ) (C : ℝ) (hi : IntervalIntegrable ψ volume a b)
    (hd : ∀ z ∈ Icc a b, φ z = φ a+∫ s in a..z, ψ s)
    (hb : ∀ z ∈ Icc a b, |ψ z| ≤ C) :
    |(∫ x, φ (X x) ∂μ)-(∫ y, φ (Y y) ∂ν)| ≤ C*ε*(b-a) := by
  rw [measured_cutoff_layer μ X hX a b hab hx φ ψ hi hd,
    measured_cutoff_layer ν Y hY a b hab hy φ ψ hi hd,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (measured_weighted_tail_integrable μ X a b ψ hi)
      (measured_weighted_tail_integrable ν Y a b ψ hi),← Real.norm_eq_abs]
  nth_rw 1 [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  rw [uIoc_of_le hab] at hz
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  exact mul_le_mul (hb z (Ioc_subset_Icc_self hz)) (ht z hz) (abs_nonneg _)
    ((abs_nonneg _).trans (hb z (Ioc_subset_Icc_self hz)))

private theorem clip_average_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (a b : ℝ)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) : (∫ x, X x ∂μ) ∈ Icc a b := by
  have hi : Integrable X μ :=
    (integrable_const (max |a| |b|)).mono' hX.aestronglyMeasurable
      (hx.mono fun _ h => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs h.1 h.2)
  exact ⟨by simpa using integral_mono_ae (integrable_const a) hi (hx.mono fun _ h => h.1),
    by simpa using integral_mono_ae hi (integrable_const b) (hx.mono fun _ h => h.2)⟩

theorem child_tail_central_compare {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Γ → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (a b ε p : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε) (hp : 1 ≤ p)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) (hy : ∀ᵐ y ∂ν, Y y ∈ Icc a b)
    (ht : ∀ z ∈ Ioc a b, |measuredCutoffTail μ X z-measuredCutoffTail ν Y z| ≤ ε) :
    let mx := ∫ x, X x ∂μ
    let my := ∫ y, Y y ∂ν
    |mx-my| ≤ ε*(b-a) ∧
    |(∫ x, |X x-mx|^p ∂μ)-(∫ y, |Y y-my|^p ∂ν)| ≤ 2*p*(b-a)^p*ε := by
  intro mx my
  have hmean : |mx-my| ≤ ε*(b-a) := by
    simpa only [id_eq,one_mul] using test_compare μ ν X Y hX hY a b ε hab hε hx hy ht
      id (fun _ => 1) 1 intervalIntegrable_const (fun z _ => by simp) (fun _ _ => by simp)
  refine ⟨hmean,?_⟩
  have hmx : mx ∈ Icc a b := clip_average_mem μ X hX a b hx
  have hmy : my ∈ Icc a b := clip_average_mem ν Y hY a b hy
  let C := p*(b-a)^(p-1)
  have hp₀ := zero_le_one.trans hp
  have hw := sub_nonneg.mpr hab
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (m z) (hm : m ∈ Icc a b) (hz : z ∈ Icc a b) : |capPowerSlope m p z| ≤ C := by
    rw [cap_power_slope_abs _ _ _ hp]
    apply mul_le_mul_of_nonneg_left _ hp₀
    apply Real.rpow_le_rpow (abs_nonneg _) _ (sub_nonneg.mpr hp)
    rw [abs_le]
    constructor <;> linarith [hm.1,hm.2,hz.1,hz.2]
  have h₁ := test_compare μ ν X Y hX hY a b ε hab hε hx hy ht
    (fun x => |x-mx|^p) (capPowerSlope mx p) C (cap_power_slope_integrable _ _ _ _ hp)
    (fun z hz => by rw [cap_power_slope_integral _ _ _ _ hp hz.1]; ring)
    (fun z hz => hb _ _ hmx hz)
  have h₂ (y) (hy : Y y ∈ Icc a b) : abs (|Y y-mx|^p - |Y y-my|^p) ≤ C*(ε*(b-a)) := by
    have he : (∫ t in my..mx, capPowerSlope (Y y) p t) = |Y y-mx|^p - |Y y-my|^p := by
      rw [abs_sub_comm (Y y) mx,abs_sub_comm (Y y) my]
      rcases le_total my mx with h|h
      · exact cap_power_slope_integral _ _ _ _ hp h
      rw [intervalIntegral.integral_symm,cap_power_slope_integral _ _ _ _ hp h,neg_sub]
    rw [← he,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans (mul_le_mul_of_nonneg_left hmean hC)
    intro t ht
    rw [Real.norm_eq_abs]
    exact hb _ _ hy ⟨(le_min hmy.1 hmx.1).trans ht.1.le,ht.2.trans (max_le hmy.2 hmx.2)⟩
  have hi (m : ℝ) : Integrable (fun y => |Y y-m|^p) ν :=
    (ClipBound.continuous_read {y | Y y ∈ Icc a b} a b (fun z => |z-m|^p)
      ((Real.continuous_rpow_const hp₀).comp (continuous_id.sub continuous_const).abs)
      Y hY (fun _ h => h)).integrable ν hy
  have h₃ : |(∫ y, |Y y-mx|^p ∂ν)-(∫ y, |Y y-my|^p ∂ν)| ≤ C*(ε*(b-a)) := by
    rw [← integral_sub (hi mx) (hi my),← Real.norm_eq_abs]
    simpa only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs] using! norm_integral_le_of_norm_le (integrable_const (μ := ν) (C*(ε*(b-a))))
      (hy.mono fun y h => by rw [Real.norm_eq_abs]; exact h₂ y h)
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold C
  have he : (b-a)^(p-1)*(b-a) = (b-a)^p := by
    nth_rw 2 [← Real.rpow_one (b-a)]
    rw [← Real.rpow_add' hw (by linarith : p-1+1 ≠ 0),sub_add_cancel]
  linear_combination 2*p*ε*he
end
end WindowMerge
