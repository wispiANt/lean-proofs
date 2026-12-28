module

public import Joined.Recover.BoundedWidthPricing
public import Joined.Recover.GridScoreLaw

@[expose] public section

open Set Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal NNReal

namespace Window.Recover

theorem poissonGrid_finite {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) :
    IsFiniteMeasure (poissonGridMeasure rate b v) := by
  unfold poissonGridMeasure
  haveI (i : ι) : IsFiniteMeasure (ENNReal.ofReal ((rate i : ℝ)*b i^2) • Measure.dirac (b i)) :=
    ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure ((v : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  infer_instance

theorem poissonGrid_support {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0)
    (hb : ∀ i, |b i| ≤ 1) : poissonGridMeasure rate b v (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  unfold poissonGridMeasure
  have hS : MeasurableSet (Icc (-1 : ℝ) 1)ᶜ := measurableSet_Icc.compl
  have hh (i : ι) : b i ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hb i)
  simp [Measure.add_apply,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply',hS,hh]

theorem poissonGrid_integral {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ)
    (v : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂poissonGridMeasure rate b v) =
      (v : ℝ)*f 0+∑ i, (rate i : ℝ)*b i^2*f (b i) := by
  have hi (i : ι) : Integrable f (ENNReal.ofReal ((rate i : ℝ)*b i^2) • Measure.dirac (b i)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac (b i))).smul_measure ENNReal.ofReal_ne_top
  have h₀ : Integrable f ((v : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac (0 : ℝ))).smul_measure ENNReal.coe_ne_top
  rw [poissonGridMeasure,integral_add_measure h₀ (integrable_finsetSum_measure.mpr fun i _ => hi i),
    integral_finsetSum_measure fun i _ => hi i]
  have hnonneg (i : ι) : 0 ≤ (rate i : ℝ)*b i^2 := by positivity
  simp_rw [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.coe_toReal,ENNReal.toReal_ofReal (hnonneg _)]

theorem poissonGrid_mass {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) :
    (poissonGridMeasure rate b v).real univ = (v : ℝ)+∑ i, (rate i : ℝ)*b i^2 := by
  simpa only [integral_const,smul_eq_mul,mul_one] using
    poissonGrid_integral rate b v (fun _ => 1) measurable_const

noncomputable def SectionPricing.jumps {s : Sequence} {σ : SectionSpec s}
    (P : SectionPricing s σ) (i : ℕ) : FiniteMeasure ℝ :=
  ⟨poissonGridMeasure (endCellRate (s.params i).r (σ.B i)) (P.marks i) (gaussianScoreVariance (P.v i)),
   poissonGrid_finite _ _ _⟩

theorem SectionPricing.jumps_support {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) : (P.jumps i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 :=
  poissonGrid_support _ _ _ (P.marks_unit i)

theorem SectionPricing.jumps_mass {s : Sequence} {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) : ((P.jumps i).mass : ℝ) = (P.scale i)^2 := by
  change (poissonGridMeasure (endCellRate (s.params i).r (σ.B i)) (P.marks i)
    (gaussianScoreVariance (P.v i))).real univ = (P.scale i)^2
  rw [poissonGrid_mass,SectionPricing.scale,Real.sq_sqrt]
  · unfold SectionSpec.testVariance
    rw [add_comm]
    rfl
  · unfold SectionSpec.testVariance
    positivity

end Window.Recover
