module

public import Joined.WindowMerge.MeasuredTailPower

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

/-- The centered weighted survival variance over the two clipped rays
is controlled by the full centered p-moment. -/
theorem measured_spread_weighted_rays {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m R p : ℝ) (hR : 0 ≤ R) (hp : 1 ≤ p)
    (hXclip : ∀ᵐ x ∂μ, X x ∈ Icc (m-R) (m+R)) :
    let V (t : ℝ) := measuredCutoffTail μ X t*(1-measuredCutoffTail μ X t)
    (∫ z in 0..R, z^(p-1)*V (m+z))+(∫ z in 0..R, z^(p-1)*V (m-z)) ≤
      (∫ x, |X x-m|^p ∂μ)/p := by
  intro V
  let T := measuredCutoffTail μ X
  let U := measuredCutoffTail μ (fun x => -X x)
  let ψ (z : ℝ) := z^(p-1)
  have hψ : Continuous ψ := Real.continuous_rpow_const (sub_nonneg.mpr hp)
  have hT (t : ℝ) : T t ∈ Icc (0:ℝ) 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  have hVm : Measurable V := by
    have hm : Measurable T := (show Antitone T from fun a b h => measureReal_mono fun x hx => h.trans hx).measurable
    exact hm.mul (measurable_const.sub hm)
  have hV₀ (t : ℝ) : 0 ≤ V t := mul_nonneg (hT t).1 (sub_nonneg.mpr (hT t).2)
  have hV₁ (t : ℝ) : V t ≤ 1 :=
    (mul_le_of_le_one_right (hT t).1 (by linarith [(hT t).1])).trans (hT t).2
  have hiV (f : ℝ → ℝ) (hf : Measurable f) :
      IntervalIntegrable (fun z => ψ z*V (f z)) volume 0 R := by
    have hb : IntervalIntegrable (fun z => V (f z)) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact (integrable_const (1:ℝ)).mono' (hVm.comp hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hV₀ _)]; exact hV₁ _)
    exact hb.continuousOn_mul hψ.continuousOn
  have hiT : IntervalIntegrable (fun z => ψ z*T (m+z)) volume 0 R := by
    have hmono : Antitone (fun z => T (m+z)) := fun x y h =>
      measureReal_mono fun _ hx => (add_le_add le_rfl h).trans hx
    have h := hmono.intervalIntegrable (μ := volume) (a := 0) (b := R)
    exact h.continuousOn_mul hψ.continuousOn
  have hiU : IntervalIntegrable (fun z => ψ z*U (-m+z)) volume 0 R := by
    have hmono : Antitone (fun z => U (-m+z)) := fun x y h =>
      measureReal_mono fun _ hx => (add_le_add le_rfl h).trans hx
    have h := hmono.intervalIntegrable (μ := volume) (a := 0) (b := R)
    exact h.continuousOn_mul hψ.continuousOn
  have hpos : (∫ z in 0..R, ψ z*V (m+z)) ≤ ∫ z in 0..R, ψ z*T (m+z) :=
    intervalIntegral.integral_mono_on hR (hiV _ (measurable_const.add measurable_id)) hiT
      (fun z hz => mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hT _).1 (by linarith [(hT (m+z)).1]))
        (Real.rpow_nonneg hz.1 _))
  have hneg : (∫ z in 0..R, ψ z*V (m-z)) ≤ ∫ z in 0..R, ψ z*U (-m+z) := by
    refine intervalIntegral.integral_mono_on hR (hiV _ (measurable_const.sub measurable_id)) hiU ?_
    intro z hz
    have hcompl : 1-T (m-z) = μ.real {x | m-z ≤ X x}ᶜ := by
      rw [measureReal_compl (measurableSet_le measurable_const hX)]
      simp [T, measuredCutoffTail, measureReal_def]
    have hsub : {x | m-z ≤ X x}ᶜ ⊆ {x | -m+z ≤ -X x} := fun x hx => by
      have hx' : X x < m-z := lt_of_not_ge (show ¬ m-z ≤ X x from hx)
      change -m+z ≤ -X x
      linarith
    have hbound : V (m-z) ≤ U (-m+z) := by
      change T (m-z)*(1-T (m-z)) ≤ _
      rw [hcompl]
      exact (mul_le_of_le_one_left measureReal_nonneg (hT _).2).trans (measureReal_mono hsub)
    exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hz.1 _)
  have hplus := measured_centered_upper_tail_power μ X hX m R p hR
    (zero_lt_one.trans_le hp) (hXclip.mono fun _ hx => hx.2)
  have hminus := measured_centered_upper_tail_power μ (fun x => -X x) hX.neg (-m) R p hR
    (zero_lt_one.trans_le hp) (hXclip.mono fun _ hx => by linarith [hx.1])
  have he (x : Ω) : |X x-m|^p = (max (X x-m) 0)^p+(max (-X x-(-m)) 0)^p := by
    rw [show -X x-(-m) = -(X x-m) by ring]
    rcases le_total 0 (X x-m) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h),
        Real.zero_rpow (zero_lt_one.trans_le hp).ne', add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h),
        Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_add]
  have hI (Y : Ω → ℝ) (hYm : Measurable Y) (hYi : ∀ᵐ x ∂μ, Y x ≤ R) :
      Integrable (fun x => (max (Y x) 0)^p) μ := by
    refine (integrable_const (R^p : ℝ)).mono'
      (((Real.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp
        (hYm.max measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hYi] with x hx
    change ‖(max (Y x) 0)^p‖ ≤ R^p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le hx hR) (zero_le_one.trans hp)
  have hI₁ := hI (fun x => X x-m) (hX.sub_const _) (hXclip.mono fun _ hx => by linarith [hx.2])
  have hI₂ := hI (fun x => -X x-(-m)) (hX.neg.sub_const _) (hXclip.mono fun _ hx => by linarith [hx.1])
  refine (add_le_add hpos hneg).trans_eq ?_
  rw [show (∫ z in 0..R, ψ z*T (m+z)) = _ from hplus,
    show (∫ z in 0..R, ψ z*U (-m+z)) = _ from hminus,
    ← add_div, show (∫ x, |X x-m|^p ∂μ) =
      (∫ x, (max (X x-m) 0)^p ∂μ)+(∫ x, (max (-X x-(-m)) 0)^p ∂μ) by
        simp_rw [he]; exact integral_add hI₁ hI₂]

end
end WindowMerge
