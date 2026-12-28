module

public import Joined.WindowMerge.MeasuredTailPower

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

/-- A truncated upper tail has a power-excess representation with no
atom correction, including when the law has mass at the truncation. -/
theorem measured_upper_tail_power_excess {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (R U p : ℝ) (hR : 0 ≤ R) (hRU : R ≤ U) (hp : 0 < p)
    (hXupper : ∀ᵐ x ∂μ, X x ≤ U) :
    (∫ x, (max (X x) R)^p-R^p ∂μ) =
      ∫ z in R..U, p*z^(p-1)*measuredCutoffTail μ X z := by
  let Y (x : Ω) := max (X x) R
  let ψ (z : ℝ) := p*z^(p-1)
  have hYm : Measurable Y := hX.max measurable_const
  have hclip : ∀ᵐ x ∂μ, Y x ∈ Icc R U :=
    hXupper.mono fun _ h => ⟨le_max_right _ _, max_le h hRU⟩
  have hI : IntervalIntegrable ψ volume R U :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul _
  have hprim (z : ℝ) (hz : z ∈ Icc R U) : z^p = R^p+∫ s in R..z, ψ s := by
    dsimp only [ψ]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p-1)),
      show p-1+1=p by ring, mul_div_cancel₀ _ hp.ne']
    ring
  have he := measured_cutoff_layer μ Y hYm R U hRU hclip (fun x => x^p) ψ hI hprim
  have htail (z : ℝ) (hz : z ∈ Ioc R U) :
      measuredCutoffTail μ Y z = measuredCutoffTail μ X z := by
    unfold measuredCutoffTail
    congr 1
    ext x
    change z ≤ max (X x) R ↔ z ≤ X x
    rw [le_max_iff, or_iff_left (not_le_of_gt hz.1)]
  have hEq : (∫ z in R..U, ψ z*measuredCutoffTail μ Y z) =
      ∫ z in R..U, ψ z*measuredCutoffTail μ X z := by
    simp_rw [intervalIntegral.integral_of_le hRU]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz => congrArg (ψ z * ·) (htail z hz)
  have hi : Integrable (fun x => (Y x)^p) μ := by
    refine (integrable_const (U^p : ℝ)).mono'
      (((Real.continuous_rpow_const hp.le).measurable.comp hYm).aestronglyMeasurable) ?_
    filter_upwards [hclip] with x hx
    change ‖(Y x)^p‖ ≤ U^p
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hR.trans hx.1) _)]
    exact Real.rpow_le_rpow (hR.trans hx.1) hx.2 hp.le
  change (∫ x, (Y x)^p-R^p ∂μ) = _
  rw [integral_sub hi (integrable_const _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, he, hEq]
  ring

/-- Controlling the power excess at half the threshold controls the
full truncated moment above the threshold. -/
theorem power_tail_from_half_excess (x R p : ℝ) (hR : 0 ≤ R) (hp : 1 ≤ p) :
    (if R < x then x^p else 0) ≤ 2*((max x (R/2))^p-(R/2)^p) := by
  have hr : 0 ≤ R/2 := by positivity
  by_cases hx : R < x
  · have hx' : 0 ≤ x := hR.trans hx.le
    have hl := Real.rpow_le_rpow hr (show R/2 ≤ x/2 by linarith) (zero_le_one.trans hp)
    have hhalf : (1/2:ℝ)^p ≤ 1/2 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans_eq (Real.rpow_one _)
    have heq : (x/2)^p = x^p*(1/2:ℝ)^p := by
      rw [show x/2 = x*(1/2:ℝ) by ring, Real.mul_rpow hx' (by norm_num)]
    rw [heq] at hl
    have hmul := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hx' p)
    rw [ite_eq_left hx, max_eq_left (by linarith)]
    linarith only [hl, hmul]
  · rw [ite_eq_right hx]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.rpow_le_rpow hr (le_max_right _ _) (zero_le_one.trans hp)))

theorem clipped_tail_power_integrable {Γ : Type*} [MeasurableSpace Γ] (ζ : Measure Γ) [IsProbabilityMeasure ζ]
    (T : Γ → ℝ) (hT : Measurable T) (U p : ℝ) (hp : 1 ≤ p) (a : ℝ) (ha : 0 ≤ a) (haU : a ≤ U)
    (hu : ∀ᵐ x ∂ζ, T x ≤ U) :
    Integrable (fun x => if a < T x then (T x)^p else 0) ζ := by
  apply (integrable_const (U^p : ℝ)).mono'
  · exact (Measurable.ite (measurableSet_lt measurable_const hT)
      ((Real.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp hT)
      measurable_const).aestronglyMeasurable
  · filter_upwards [hu] with x hx
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ha.trans h.le) _)]
      exact Real.rpow_le_rpow (ha.trans h.le) hx (zero_le_one.trans hp)
    · simp [Real.rpow_nonneg (ha.trans haU) p]

theorem clipped_power_excess_integrable {Γ : Type*} [MeasurableSpace Γ] (ζ : Measure Γ) [IsProbabilityMeasure ζ]
    (T : Γ → ℝ) (hT : Measurable T) (c U p : ℝ) (hc : 0 ≤ c) (hcU : c ≤ U) (hp : 1 ≤ p) (hu : ∀ᵐ x ∂ζ, T x ≤ U) :
    Integrable (fun x => (max (T x) c)^p-c^p) ζ := by
  refine ((integrable_const (U^p : ℝ)).mono' ?_ ?_).sub (integrable_const (c^p))
  · exact ((Real.continuous_rpow_const (zero_le_one.trans hp)).measurable.comp
      (hT.max measurable_const)).aestronglyMeasurable
  · filter_upwards [hu] with x hx
    change ‖(max (T x) c)^p‖ ≤ U^p
    have hnon := hc.trans (le_max_right (T x) c)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnon _)]
    exact Real.rpow_le_rpow hnon (max_le hx hcU) (zero_le_one.trans hp)

theorem cutoff_weighted_tail_integrable {Γ : Type*} [MeasurableSpace Γ]
    (ζ : Measure Γ) [IsProbabilityMeasure ζ] (T : Γ → ℝ) (c U p : ℝ) (hp : 1 ≤ p) :
    IntervalIntegrable (fun z => p*z^(p-1)*measuredCutoffTail ζ T z) volume c U := by
  have ht : Antitone (measuredCutoffTail ζ T) :=
    fun _ _ h => measureReal_mono fun _ hx => h.trans hx
  have hi : IntervalIntegrable (measuredCutoffTail ζ T) volume c U := ht.intervalIntegrable
  exact hi.continuousOn_mul ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).const_mul p).continuousOn

/-- A weighted exceptional tail in the score-cap comparison controls its
contribution to the truncated moment. The boundary terms are absorbed by
starting the integrated comparison at half the requested threshold. -/
theorem measured_tail_power_transfer_ae {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (R U p : ℝ) (hR : 0 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p)
    (hXupper : ∀ᵐ x ∂μ, X x ≤ U) (hYupper : ∀ᵐ y ∂ν, Y y ≤ U)
    (err : ℝ → ℝ) (hi : IntervalIntegrable (fun z => p*z^(p-1)*err z) volume (R/2) U)
    (hcomp : ∀ᵐ z ∂volume.restrict (Icc (R/2) U), measuredCutoffTail μ X z ≤ measuredCutoffTail ν Y z+err z) :
    (∫ x, if R < X x then (X x)^p else 0 ∂μ) ≤
      2*((∫ y, if R/2 < Y y then (Y y)^p else 0 ∂ν)+
        (∫ z in R/2..U, p*z^(p-1)*err z)) := by
  let c := R/2
  have hc : 0 ≤ c := by positivity
  have hcU : c ≤ U := by dsimp [c]; linarith
  have hweight : Continuous (fun z : ℝ => p*z^(p-1)) :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hp)).const_mul p
  have hXtail := clipped_tail_power_integrable μ X hX U p hp R hR hRU hXupper
  have hYtail := clipped_tail_power_integrable ν Y hY U p hp c hc hcU hYupper
  have hXex := clipped_power_excess_integrable μ X hX c U p hc hcU hp hXupper
  have hYex := clipped_power_excess_integrable ν Y hY c U p hc hcU hp hYupper
  have hXcomp := integral_mono hXtail (hXex.const_mul 2) fun x => power_tail_from_half_excess (X x) R p hR hp
  have hYcomp := integral_mono hYex hYtail fun y => by
    change (max (Y y) c)^p-c^p ≤ if c < Y y then (Y y)^p else 0
    split_ifs with hy
    · rw [max_eq_left hy.le]
      exact sub_le_self _ (Real.rpow_nonneg hc _)
    · rw [max_eq_right (le_of_not_gt hy), sub_self]
  have hm := intervalIntegral.integral_mono_ae_restrict hcU (cutoff_weighted_tail_integrable μ X c U p hp) ((cutoff_weighted_tail_integrable ν Y c U p hp).add hi) (by
    filter_upwards [hcomp,ae_restrict_mem (μ := volume) measurableSet_Icc] with z h hz
    simpa only [Pi.add_apply, mul_add] using
      (mul_le_mul_of_nonneg_left h (mul_nonneg (zero_le_one.trans hp)
        (Real.rpow_nonneg (hc.trans hz.1) _))))
  rw [intervalIntegral.integral_add (cutoff_weighted_tail_integrable ν Y c U p hp) hi,
    ← measured_upper_tail_power_excess μ X hX c U p hc hcU (by linarith) hXupper,
    ← measured_upper_tail_power_excess ν Y hY c U p hc hcU (by linarith) hYupper] at hm
  rw [integral_const_mul] at hXcomp
  exact hXcomp.trans (mul_le_mul_of_nonneg_left
    (hm.trans (add_le_add hYcomp le_rfl)) (by norm_num))

theorem measured_tail_power_transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (R U p : ℝ) (hR : 0 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p)
    (hXupper : ∀ᵐ x ∂μ, X x ≤ U) (hYupper : ∀ᵐ y ∂ν, Y y ≤ U)
    (err : ℝ → ℝ) (hi : IntervalIntegrable (fun z => p*z^(p-1)*err z) volume (R/2) U)
    (hcomp : ∀ z ∈ Icc (R/2) U, measuredCutoffTail μ X z ≤ measuredCutoffTail ν Y z+err z) :
    (∫ x, if R < X x then (X x)^p else 0 ∂μ) ≤
      2*((∫ y, if R/2 < Y y then (Y y)^p else 0 ∂ν)+
        (∫ z in R/2..U, p*z^(p-1)*err z)) := by
  apply measured_tail_power_transfer_ae μ ν X Y hX hY R U p hR hRU hp hXupper hYupper err hi
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with z hz
  exact hcomp z hz

end
end WindowMerge
