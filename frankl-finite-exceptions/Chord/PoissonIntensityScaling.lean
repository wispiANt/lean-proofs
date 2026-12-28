module

public import Chord.PoissonIntensityFinite
public import Chord.PoissonLawExistence

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

theorem poissonSum_scale_intensity {P ν : Measure ℝ} [IsProbabilityMeasure P] {c a : ℝ}
    (ha : 0 ≤ a) (h : PoissonSum P (a*c) ν id) :
    PoissonSum P c (ENNReal.ofReal a • ν) id := by
  refine ⟨h.1,h.2.1,fun t ht => ?_⟩
  rw [h.2.2 t ht,integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul]
  congr 1
  ring

theorem compoundPoissonLaw_poissonSum_scaledFinite (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) (hs : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) :
    letI := normalizedMarks_isProbability ν hν
    PoissonSum (compoundPoissonLaw (a*(c*ν.real univ)).toNNReal (normalizedMarks ν))
      c (ENNReal.ofReal a • ν) id := by
  let := normalizedMarks_isProbability ν hν
  have h := compoundPoissonLaw_poissonSum_of_finite ν hν hs (mul_nonneg ha hc)
  rw [mul_assoc] at h
  exact poissonSum_scale_intensity ha h

theorem compoundPoissonLaw_poissonSum_atom {w : ℝ} (hw : 0 ≤ w)
    {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    PoissonSum (compoundPoissonLaw (c*a).toNNReal (Measure.dirac w))
      c (ENNReal.ofReal a • Measure.dirac w) id := by
  let r := (c*a).toNNReal
  have hr : (r : ℝ) = c*a := Real.coe_toNNReal _ (mul_nonneg hc ha)
  have hs : ∀ᵐ x ∂Measure.dirac w, 0 ≤ x := by simp [hw]
  refine ⟨measurable_id,compoundPoissonLaw_nonneg r (Measure.dirac w) hs,fun t ht => ?_⟩
  change laplace (compoundPoissonLaw r (Measure.dirac w)) t = _
  rw [laplace_compoundPoissonLaw r (Measure.dirac w) hs ht,hr,laplace,
    integral_dirac,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal ha,smul_eq_mul]
  congr 1
  ring

end Chord
