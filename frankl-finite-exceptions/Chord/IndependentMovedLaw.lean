module

public import Chord.ExtremalCompactness

@[expose] public section

/-! Lower semicontinuity of the complementary tail of a sum with a moving quota. -/

open MeasureTheory Filter Set
open scoped unitInterval Topology

namespace Chord

noncomputable def movedIndependentLaw {d : ℕ}
    (p : (Fin d → ProbabilityMeasure I) × ℝ) : Measure ℝ :=
  (Measure.pi (fun i => toRealLaw (p.1 i))).map
    (fun y : Fin d → ℝ => (∑ i, y i)+max 0 ((d : ℝ)-p.2))

private instance {d : ℕ} (p : (Fin d → ProbabilityMeasure I) × ℝ) :
    IsProbabilityMeasure (movedIndependentLaw p) :=
  (Measure.isProbabilityMeasure_map_iff
    (((measurable_iidSum d).add measurable_const).aemeasurable)).mpr inferInstance

private theorem movedIndependentLaw_nonneg {d : ℕ} (p : (Fin d → ProbabilityMeasure I) × ℝ) :
    ∀ᵐ y ∂movedIndependentLaw p, 0 ≤ y := by
  apply (ae_map_iff
    (((measurable_iidSum d).add measurable_const).aemeasurable)
    (measurableSet_le measurable_const measurable_id)).mpr
  have h (i : Fin d) : ∀ᵐ y ∂Measure.pi (fun j => toRealLaw (p.1 j)), 0 ≤ y i :=
    (measurePreserving_eval (fun j => toRealLaw (p.1 j)) i).quasiMeasurePreserving.ae
      ((toRealLaw_support (p.1 i)).mono fun _ ht => ht.1)
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact add_nonneg (Finset.sum_nonneg (fun i _ => hy i)) (le_max_left _ _)

private theorem movedIndependentLaw_laplace {d : ℕ} (p : (Fin d → ProbabilityMeasure I) × ℝ)
    (t : ℝ) :
    laplace (movedIndependentLaw p) t =
      Real.exp (-t*max 0 ((d : ℝ)-p.2)) * ∏ i, laplace (toRealLaw (p.1 i)) t := by
  unfold laplace movedIndependentLaw
  have hsum : Measurable (fun y : Fin d → ℝ => (∑ i, y i)+max 0 ((d : ℝ)-p.2)) :=
    (measurable_iidSum d).add_const _
  rw [integral_map hsum.aemeasurable
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-t*y))).aestronglyMeasurable]
  change (∫ y, Real.exp (-t*((∑ i, y i)+max 0 ((d : ℝ)-p.2)))
    ∂Measure.pi (fun i => toRealLaw (p.1 i))) = _
  simp only [mul_add,Real.exp_add,Finset.mul_sum,Real.exp_sum]
  simp_rw [mul_comm _ (Real.exp (-t*max 0 ((d : ℝ)-p.2)))]
  rw [integral_const_mul,integral_fintype_prod_eq_prod (fun (_ : Fin d) (y : ℝ) => Real.exp (-t*y))]

theorem movedIndependentLaw_upperSemicontinuous (d : ℕ) :
    UpperSemicontinuous (fun p : (Fin d → ProbabilityMeasure I) × ℝ =>
      (movedIndependentLaw p).real (Iic (d : ℝ))) := by
  intro ρ v hv
  have hT (k : ℕ) : Tendsto (fun p => laplace (movedIndependentLaw p) k) (𝓝 ρ)
      (𝓝 (laplace (movedIndependentLaw ρ) k)) := by
    simp only [movedIndependentLaw_laplace]
    have hc (i : Fin d) : Continuous (fun p : (Fin d → ProbabilityMeasure I) × ℝ =>
        laplace (toRealLaw (p.1 i)) k) :=
      (continuous_toRealLaw_integral _ (by fun_prop)).comp ((continuous_apply i).comp continuous_fst)
    have hm : Continuous (fun p : (Fin d → ProbabilityMeasure I) × ℝ =>
        Real.exp (-(k : ℝ)*max 0 ((d : ℝ)-p.2))) := by fun_prop
    exact (hm.mul (continuous_finsetProd _ fun i _ => hc i)).continuousAt
  exact eventually_lowerTail_lt_of_laplace_tendsto
    (movedIndependentLaw_nonneg ρ) movedIndependentLaw_nonneg hT hv

end Chord
