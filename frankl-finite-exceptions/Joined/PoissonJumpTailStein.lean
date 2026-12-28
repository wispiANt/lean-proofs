module

public import Mathlib.Probability.CDF
public import Joined.PoissonCenteredMecke

@[expose] public section

/-! Stein's jump term for a finite component and an arbitrary
independent remainder, evaluated at the actual closed cut. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

theorem poisson_finite_jump_tail_stein (r : ℝ≥0) (Q R : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) (b : ℝ) :
    let P := poissonCompound r Q
    let c := poissonAddedMean r Q
    let T := poissonLawTranslate (poissonLawSum R P) (-c)
    (∫ z : ℝ × ℝ, (if z.1+z.2-c ≤ b then z.2-c else 0)
      ∂(R : Measure ℝ).prod (P : Measure ℝ)) =
      (r:ℝ)*∫ w, w*(((T : Measure ℝ).real (Iic (b-w)))-((T : Measure ℝ).real (Iic b)))
        ∂(Q : Measure ℝ) := by
  intro P c T
  let F := cdf (R : Measure ℝ)
  let f (x : ℝ) := F (b+c-x)
  have hm : Measurable f :=
    F.mono.measurable.comp (by fun_prop : Measurable (fun x : ℝ => b+c-x))
  have hB (x : ℝ) : |f x| ≤ 1 := by
    change |F (b+c-x)| ≤ 1
    rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hStein := poisson_compound_centered_mecke r Q hQ f hm 1 hB
  have hInt (x : ℝ) : (∫ y, f (y+x) ∂(P : Measure ℝ)) =
      (T : Measure ℝ).real (Iic (b-x)) := by
    have h := poissonLawTranslate_tail (poissonLawSum R P) (-c) (b-x+c)
    rw [add_neg_cancel_right,poissonLawSum_closed_tail] at h
    change (T : Measure ℝ).real _ = _ at h
    rw [h]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change F (b+c-(y+x)) = (R : Measure ℝ).real (Iic (b-x+c-y))
      rw [cdf_eq_real,show b+c-(y+x) = b-x+c-y by ring]
  have hInt₀ : (∫ y, f y ∂(P : Measure ℝ)) = (T : Measure ℝ).real (Iic b) := by
    simpa only [add_zero,sub_zero] using hInt 0
  change (∫ y, (y-c)*f y ∂(P : Measure ℝ)) =
    (r:ℝ)*∫ w, w*((∫ y, f (y+w) ∂(P : Measure ℝ))-
      (∫ y, f y ∂(P : Measure ℝ))) ∂(Q : Measure ℝ) at hStein
  simp_rw [hInt,hInt₀] at hStein
  rw [← hStein]
  let E : Set (ℝ × ℝ) := {z | z.1+z.2-c ≤ b}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have he : (fun z : ℝ × ℝ => if z.1+z.2-c ≤ b then z.2-c else 0) =
      E.indicator (fun z => z.2-c) := by funext z; rfl
  rw [he,integral_prod_symm]
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (∫ y, E.indicator (fun p => p.2-c) (y,z) ∂(R : Measure ℝ)) = (z-c)*f z
      have hI : (fun y => E.indicator (fun p => p.2-c) (y,z)) =
          (Iic (b+c-z)).indicator (fun _ => z-c) := by
        funext y
        have he' : (y,z) ∈ E ↔ y ∈ Iic (b+c-z) := by
          change y+z-c ≤ b ↔ y ≤ b+c-z
          constructor <;> intro h <;> linarith only [h]
        by_cases hy : y ∈ Iic (b+c-z)
        · simp only [indicator_of_mem (he'.mpr hy),indicator_of_mem hy]
        · simp only [indicator_of_notMem (he'.not.mpr hy),indicator_of_notMem hy]
      rw [hI,integral_indicator measurableSet_Iic, setIntegral_const,smul_eq_mul]
      change _ = (z-c)*cdf (R : Measure ℝ) (b+c-z)
      rw [cdf_eq_real]
      ring
  · exact ((poisson_compound_mark_integrable r Q hQ).sub (integrable_const c)).comp_snd (R : Measure ℝ) |>.indicator hE

end Diffuse
