module

public import Chord.CompoundPoissonExponential
public import Chord.PoissonAddition

@[expose] public section

/-! Normalize a finite intensity to a rate and a probability of marks. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

noncomputable def normalizedMarks (ν : Measure ℝ) : Measure ℝ := (ν univ)⁻¹ • ν

theorem normalizedMarks_isProbability (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    IsProbabilityMeasure (normalizedMarks ν) := by
  have h : ν univ ≠ 0 := fun hz => hν (Measure.measure_univ_eq_zero.mp hz)
  constructor
  rw [normalizedMarks,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem normalizedMarks_support (ν : Measure ℝ) {s : Set ℝ} (hs : ∀ᵐ y ∂ν, y ∈ s) :
    ∀ᵐ y ∂normalizedMarks ν, y ∈ s :=
  Measure.ae_smul_measure hs _

theorem normalizedMarks_integral (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℝ → ℝ) :
    (∫ y, f y ∂normalizedMarks ν) = (ν.real univ)⁻¹*(∫ y, f y ∂ν) := by
  rw [normalizedMarks,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  rfl

theorem compoundPoissonLaw_poissonSum_of_finite (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    letI := normalizedMarks_isProbability ν hν
    PoissonSum (compoundPoissonLaw (c*ν.real univ).toNNReal (normalizedMarks ν)) c ν id := by
  let := normalizedMarks_isProbability ν hν
  let r := (c*ν.real univ).toNNReal
  have hM : 0 < ν.real univ := ENNReal.toReal_pos
    (fun hz => hν (Measure.measure_univ_eq_zero.mp hz)) (measure_ne_top _ _)
  have hr : (r : ℝ) = c*ν.real univ := Real.coe_toNNReal _ (mul_nonneg hc hM.le)
  have hs' := normalizedMarks_support ν hs
  refine ⟨measurable_id,compoundPoissonLaw_nonneg r (normalizedMarks ν) (hs'.mono fun _ h => h.1),
    fun t ht => ?_⟩
  change laplace (compoundPoissonLaw r (normalizedMarks ν)) t = _
  rw [laplace_compoundPoissonLaw r (normalizedMarks ν) (hs'.mono fun _ h => h.1) ht,hr]
  unfold laplace
  rw [normalizedMarks_integral]
  have hI : Integrable (fun x : ℝ => Real.exp (-t*x)) ν :=
    (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop : Continuous
      (fun x : ℝ => Real.exp (-t*x))).aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hs.mono fun _ h => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h.1))
  rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul,mul_one]
  congr 1
  field_simp [hM.ne']

end Chord
