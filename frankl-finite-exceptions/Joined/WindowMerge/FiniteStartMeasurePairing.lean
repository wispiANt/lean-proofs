module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Joined.WindowMerge.StartProductPairing

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

private theorem finite_real_integrable {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    Integrable f μ := by
  refine Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ x, |f x|)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ _)

theorem finite_start_measure_pairing {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] (J : X → Y → ℝ)
    (hatom : ∀ a b, μ.real {(a,b)} = J a b) (f : X → ℝ) (g : Y → ℝ) :
    (∫ z, f z.1*g z.2 ∂μ) = ∑ a, ∑ b, J a b*f a*g b := by
  rw [integral_fintype (finite_real_integrable μ _),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [smul_eq_mul,hatom,mul_assoc]

theorem finite_start_measure_left_moment {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] (J : X → Y → ℝ)
    (hatom : ∀ a b, μ.real {(a,b)} = J a b) (f : X → ℝ) :
    Real.sqrt (∫ z, (f z.1)^2 ∂μ) = finiteMarginalL2 (fun a => ∑ b, J a b) f := by
  have h := finite_start_measure_pairing μ J hatom (fun x => (f x)^2) (fun _ => 1)
  simp only [one_mul,mul_one] at h
  simpa only [finiteMarginalL2,Finset.sum_mul] using congrArg Real.sqrt h

theorem finite_start_measure_right_moment {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] (J : X → Y → ℝ)
    (hatom : ∀ a b, μ.real {(a,b)} = J a b) (g : Y → ℝ) :
    Real.sqrt (∫ z, (g z.2)^2 ∂μ) = finiteMarginalL2 (fun b => ∑ a, J a b) g := by
  have h := finite_start_measure_pairing μ J hatom (fun _ => 1) (fun y => (g y)^2)
  simp only [one_mul,mul_one] at h
  rw [Finset.sum_comm] at h
  simpa only [finiteMarginalL2,Finset.sum_mul] using congrArg Real.sqrt h

end
end WindowMerge
