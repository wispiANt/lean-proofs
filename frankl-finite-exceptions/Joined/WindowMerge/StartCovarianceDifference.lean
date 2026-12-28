module

public import Joined.WindowMerge.ActualStartSlice

@[expose] public section

open Set MeasureTheory
open scoped Interval BigOperators

namespace WindowMerge

noncomputable section

theorem cutoff_weight_expectation_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (b u : ℝ) (hbu : b ≤ u)
    (hX : ∀ᵐ x ∂μ, X x ∈ Icc b u) (W W' : ℝ → ℝ)
    (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a) (hi : IntervalIntegrable W' volume b u)
    (hI : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u)))) :
    (∫ x, W (X x) ∂μ) = W b+(∫ s in b..u, ∫ x, if s ≤ X x then W' s else 0 ∂μ) := by
  let K (x : Ω) (s : ℝ) := if s ≤ X x then W' s else 0
  have he : (fun x => W (X x)) =ᵐ[μ] fun x => W b+∫ s in b..u, K x s := by
    filter_upwards [hX] with x hx
    exact clipped_cutoff_primitive_integral W W' b (X x) u hx.1 hx.2 hd hi
  have hK : Integrable (fun x => ∫ s in b..u, K x s) μ := by
    simp_rw [intervalIntegral.integral_of_le hbu]
    exact hI.integral_prod_left
  rw [integral_congr_ae he,integral_add (integrable_const (W b)) hK,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  simp_rw [intervalIntegral.integral_of_le hbu]
  rw [integral_integral_swap hI]

/-- The independent benchmark in a start slice uses only the
survival law of the first cutoff. -/
theorem cutoff_weight_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (b u : ℝ) (hbu : b ≤ u)
    (hX : ∀ᵐ x ∂μ, X x ∈ Icc b u) (W W' : ℝ → ℝ)
    (hd : ∀ s, HasDerivAt W (W' s) s) (hi : IntervalIntegrable W' volume b u)
    (hI : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u)))) :
    (∫ x, W (X x) ∂μ) = W b+(∫ s in b..u, ∫ x, if s ≤ X x then W' s else 0 ∂μ) := by
  exact cutoff_weight_expectation_integral μ X b u hbu hX W W'
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi hI


theorem start_slice_covariance_difference_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (P : Ω → ℝ → ℝ) (b u p J : ℝ) (hbu : b ≤ u)
    (W W' : ℝ → ℝ) (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a)
    (hi : IntervalIntegrable W' volume b u) (hX : ∀ᵐ x ∂μ, X x ∈ Icc b u)
    (hI : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (hP : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2*P q.1 q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (hb : (∫ x, P x b ∂μ) = p)
    (hparts : (∫ x, W (X x)*P x (X x) ∂μ) =
      W b*(∫ x, P x b ∂μ)+(∫ s in b..u, ∫ x, if s ≤ X x then W' s*P x s else 0 ∂μ)+J) :
    (∫ x, W (X x)*P x (X x) ∂μ)-p*(∫ x, W (X x) ∂μ) =
      (∫ s in b..u, W' s*((∫ x, if s ≤ X x then P x s else 0 ∂μ) -
        p*(∫ x, if s ≤ X x then 1 else 0 ∂μ)))+J := by
  let F (s : ℝ) := ∫ x, if s ≤ X x then W' s*P x s else 0 ∂μ
  let G (s : ℝ) := ∫ x, if s ≤ X x then W' s else 0 ∂μ
  have hF : IntervalIntegrable F volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hP.integral_prod_right
  have hG : IntervalIntegrable G volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hI.integral_prod_right
  rw [hparts,hb,cutoff_weight_expectation_integral μ X b u hbu hX W W' hd hi hI]
  have hmain : W b*p+(∫ s in b..u, F s)+J-p*(W b+∫ s in b..u, G s) =
      (∫ s in b..u, F s-p*G s)+J := by
    rw [intervalIntegral.integral_sub hF (hG.const_mul _),intervalIntegral.integral_const_mul]
    ring
  change W b*p+(∫ s in b..u, F s)+J-p*(W b+∫ s in b..u, G s) = _
  rw [hmain]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hF' : F s = W' s*(∫ x, if s ≤ X x then P x s else 0 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only [F]; split_ifs <;> ring
  have hG' : G s = W' s*(∫ x, if s ≤ X x then 1 else 0 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp only [G]; split_ifs <;> ring
  change F s-p*G s = _
  rw [hF',hG']
  ring


/-- Cancel the common boundary contribution and identify the
covariance integrand in a fixed relative-time slice. -/
theorem start_slice_covariance_difference {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (P : Ω → ℝ → ℝ) (b u p J : ℝ) (hbu : b ≤ u)
    (W W' : ℝ → ℝ) (hd : ∀ s, HasDerivAt W (W' s) s)
    (hi : IntervalIntegrable W' volume b u) (hX : ∀ᵐ x ∂μ, X x ∈ Icc b u)
    (hI : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (hP : Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then W' q.2*P q.1 q.2 else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (hb : (∫ x, P x b ∂μ) = p)
    (hparts : (∫ x, W (X x)*P x (X x) ∂μ) =
      W b*(∫ x, P x b ∂μ)+(∫ s in b..u, ∫ x, if s ≤ X x then W' s*P x s else 0 ∂μ)+J) :
    (∫ x, W (X x)*P x (X x) ∂μ)-p*(∫ x, W (X x) ∂μ) =
      (∫ s in b..u, W' s*((∫ x, if s ≤ X x then P x s else 0 ∂μ) -
        p*(∫ x, if s ≤ X x then 1 else 0 ∂μ)))+J := by
  exact start_slice_covariance_difference_integral μ X P b u p J hbu W W'
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi hX hI hP hb hparts

end
end WindowMerge
