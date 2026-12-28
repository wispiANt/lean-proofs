module

public import Chord.MeanMixture
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace Chord

noncomputable def toRealLaw (ρ : ProbabilityMeasure I) : Measure ℝ :=
  (ρ : Measure I).map (fun x : I => (x : ℝ))

instance (ρ : ProbabilityMeasure I) : IsProbabilityMeasure (toRealLaw ρ) := by
  constructor
  rw [toRealLaw, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem toRealLaw_support (ρ : ProbabilityMeasure I) :
    ∀ᵐ x ∂toRealLaw ρ, x ∈ Icc (0 : ℝ) 1 :=
  (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (ae_of_all _ fun x => x.property)

theorem continuous_toRealLaw_integral (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun ρ : ProbabilityMeasure I => ∫ x, f x ∂toRealLaw ρ) := by
  let g : C(I, ℝ) := ⟨fun x => f (x : ℝ), hf.comp continuous_subtype_val⟩
  have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact g)
  have heq (ρ : ProbabilityMeasure I) :
      (∫ x, f x ∂toRealLaw ρ) = ∫ x : I, f x ∂(ρ : Measure I) :=
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable
  simp_rw [heq]
  exact h

theorem upperSemicontinuous_iidTail (d : ℕ) (b : ℝ) :
    UpperSemicontinuous (fun ρ : ProbabilityMeasure I => iidLowerTail d (toRealLaw ρ) b) := by
  intro ρ v hv
  let Qlaw : ProbabilityMeasure I → Measure ℝ := fun ρ' => iidSumLaw d (toRealLaw ρ')
  have hnon (ρ' : ProbabilityMeasure I) : ∀ᵐ x ∂Qlaw ρ', 0 ≤ x :=
    iidSumLaw_nonneg d ((toRealLaw_support ρ').mono fun _ h => h.1)
  have hT (k : ℕ) : Tendsto (fun ρ' => laplace (Qlaw ρ') k) (𝓝 ρ) (𝓝 (laplace (Qlaw ρ) k)) := by
    simp only [Qlaw, iidSumLaw_laplace]
    have hc := continuous_toRealLaw_integral (fun x => Real.exp (- (k : ℝ) * x)) (by fun_prop)
    exact (hc.pow d).continuousAt
  exact eventually_lowerTail_lt_of_laplace_tendsto (hnon ρ) hnon hT hv

theorem exists_maximizingIID (d : ℕ) (b m : ℝ) (hm : m ∈ Icc (0 : ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, x ∂μ) = m ∧ IsMaximizingIID d b m μ := by
  let K : Set (ProbabilityMeasure I) := {ρ | (∫ x, x ∂toRealLaw ρ) = m}
  have hClosed : IsClosed K := isClosed_eq (continuous_toRealLaw_integral id continuous_id)
    continuous_const
  let ρ₀ : ProbabilityMeasure I := ⟨Measure.dirac ⟨m, hm⟩, inferInstance⟩
  have h₀ : ρ₀ ∈ K := by
    change (∫ x, x ∂toRealLaw ρ₀) = m
    simp [toRealLaw, ρ₀, Measure.map_dirac' measurable_subtype_coe]
  obtain ⟨ρ, hρ, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨ρ₀, h₀⟩ hClosed.isCompact ((upperSemicontinuous_iidTail d b).upperSemicontinuousOn K)
  refine ⟨toRealLaw ρ, inferInstance, toRealLaw_support ρ, hρ, ?_⟩
  intro ν _ hν hmν
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hc : Measurable clamp := continuous_projIcc.measurable
  let η : ProbabilityMeasure I := ⟨ν.map clamp, ⟨by
    rw [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have heq : toRealLaw η = ν := by
    rw [toRealLaw, show (η : Measure I) = ν.map clamp from rfl,
      Measure.map_map measurable_subtype_coe hc]
    calc
      _ = ν.map id := by
        apply Measure.map_congr
        filter_upwards [hν] with x hx
        change (clamp x : ℝ) = x
        simp [clamp, Set.projIcc_of_mem _ hx]
      _ = ν := Measure.map_id
  have hη : η ∈ K := by
    change (∫ x, x ∂toRealLaw η) = m
    rwa [heq]
  have h := hmax hη
  change iidLowerTail d (toRealLaw η) b ≤ iidLowerTail d (toRealLaw ρ) b at h
  rwa [heq] at h

end Chord
