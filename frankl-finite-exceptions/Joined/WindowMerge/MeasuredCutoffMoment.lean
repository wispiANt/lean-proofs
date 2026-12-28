module

public import Joined.WindowMerge.CutoffSurvivalIntegral

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

def measuredCutoffTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (z : ℝ) : ℝ := μ.real {x | z ≤ X x}

def measuredCutoffSpread {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (measuredCutoffTail μ X z*(1-measuredCutoffTail μ X z))

theorem measured_cutoff_tail_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m z p : ℝ) (hp : 0 ≤ p) (hI : Integrable (fun x => |X x-m|^p) μ) :
    |z-m|^p*(measuredCutoffTail μ X z*(1-measuredCutoffTail μ X z)) ≤ ∫ x, |X x-m|^p ∂μ := by
  let E := {x | z ≤ X x}
  let q := |z-m|^p
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  have hq : 0 ≤ q := Real.rpow_nonneg (abs_nonneg _) _
  have h₀ : 0 ≤ μ.real E := measureReal_nonneg
  have h₁ : μ.real E ≤ 1 := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_mono (subset_univ E) : μ.real E ≤ μ.real univ)
  have hbound (S : Set Ω) (hS : MeasurableSet S) (h : ∀ x ∈ S, |z-m| ≤ |X x-m|) :
      q*μ.real S ≤ ∫ x, |X x-m|^p ∂μ := by
    have hh : ∀ x, S.indicator (fun _ => q) x ≤ |X x-m|^p := by
      intro x
      by_cases hs : x ∈ S
      · simpa only [indicator_of_mem hs,q] using Real.rpow_le_rpow (abs_nonneg _) (h x hs) hp
      · simp only [indicator_of_notMem hs]
        exact Real.rpow_nonneg (abs_nonneg _) _
    have hm := integral_mono ((integrable_const q).indicator hS) hI hh
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm] at hm
    exact hm
  change q*(μ.real E*(1-μ.real E)) ≤ _
  by_cases hz : m ≤ z
  · have h := hbound E hE (fun x hx => by
      change z ≤ X x at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg (sub_nonneg.mpr (hz.trans hx))]
      linarith only [hx])
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h₀ (by linarith)) hq).trans h
  · have h := hbound Eᶜ hE.compl (fun x hx => by
      have hx' : X x < z := lt_of_not_ge (show ¬z ≤ X x from hx)
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz)),
        abs_of_nonpos (sub_nonpos.mpr (hx'.le.trans (le_of_not_ge hz)))]
      linarith only [hx'])
    rw [measureReal_compl hE] at h
    have huniv : μ.real univ = 1 := by simp [measureReal_def]
    rw [huniv] at h
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr h₁) h₁) hq).trans h

/-- The survival spread of a continuously distributed cutoff has
the same linear bound as for finite cutoff laws. -/
theorem measured_cutoff_spread_rays {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m s p : ℝ) (hs : 0 < s) (hp : 2 < p)
    (hM : Integrable (fun x => |X x-m|^p) μ)
    (hbound : (∫ x, |X x-m|^p ∂μ) ≤ s^p) :
    (∫ x in Ioi 0, measuredCutoffSpread μ X (m+x)) +
      (∫ x in Ioi 0, measuredCutoffSpread μ X (m-x)) ≤ (2+4/(p-2))*s := by
  let T := measuredCutoffTail μ X
  let A := measuredCutoffSpread μ X
  have hT₀ (x : ℝ) : 0 ≤ T x := measureReal_nonneg
  have hT₁ (x : ℝ) : T x ≤ 1 := by
    change μ.real {y | x ≤ X y} ≤ 1
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_mono (subset_univ {y | x ≤ X y}) : μ.real {y | x ≤ X y} ≤ μ.real univ)
  have hT : Measurable T := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun y hy => hab.trans hy)
  have hA : Measurable A := Real.continuous_sqrt.measurable.comp (hT.mul (measurable_const.sub hT))
  have hA₀ (z : ℝ) : 0 ≤ A z := Real.sqrt_nonneg _
  have hA₁ (z : ℝ) : A z ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (T z-1/2)])
  have hpow (z : ℝ) : |z-m|^p*(A z)^2 ≤ s^p := by
    change |z-m|^p*(Real.sqrt (T z*(1-T z)))^2 ≤ _
    rw [Real.sq_sqrt (mul_nonneg (hT₀ z) (sub_nonneg.mpr (hT₁ z)))]
    exact (measured_cutoff_tail_moment μ X hX m z p (by linarith) hM).trans hbound
  have hplus := one_sided_survival_integral (fun x => A (m+x)) s p hs hp
    (hA.comp (measurable_const.add measurable_id)) (fun _ => hA₀ _) (fun _ _ => hA₁ _) (by
      intro x hx
      have h := hpow (m+x)
      rwa [show m+x-m=x by ring,abs_of_pos hx] at h)
  have hminus := one_sided_survival_integral (fun x => A (m-x)) s p hs hp
    (hA.comp (measurable_const.sub measurable_id)) (fun _ => hA₀ _) (fun _ _ => hA₁ _) (by
      intro x hx
      have h := hpow (m-x)
      rwa [show m-x-m=-x by ring,abs_neg,abs_of_pos hx] at h)
  change (∫ x in Ioi 0, A (m+x))+(∫ x in Ioi 0, A (m-x)) ≤ _
  refine (add_le_add hplus hminus).trans_eq ?_
  ring

end
end WindowMerge
