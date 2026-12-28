module

public import Joined.Recover.SectionCarrierBridge
public import Joined.Recover.SectionMeasurable

@[expose] public section

open Set Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal

namespace Window.Recover

noncomputable section

theorem section_widen_law (a : Parameters) (B : ℕ) (hEnds : 2*B*a.r ≤ a.n)
    (hr : 0 < a.r) (hd : a.d ≤ a.n) (hcap : 4*B ≤ 2*B*a.r) :
    (endTypeLaw a B).map (section_widenType hcap) = (sectionTypeLaw a hr hd B).toMeasure := by
  classical
  have hSlice : (sliceMeasure a).map (fun X => X.map (sectionLayout hEnds).symm.toEmbedding) =
      Measure.uniformOfFinset (sectionUniformSet a B) :=
    section_uniform_map_equiv (sectionLayout hEnds).symm a.d
  unfold endTypeLaw sectionTypeLaw
  rw [sectionFiberPMF_toMeasure_map, ← hSlice,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext X
  exact (section_rowType_split hEnds hr hcap X).symm

theorem section_mass_eq_product {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (ha : (s.params i).Valid) (E : EndType (σ.B i) → Set (Vec (σ.middle i))) (hE : ∀ τ, MeasurableSet (E τ)) :
    σ.mass i E =
      ((endTypeLaw (s.params i) (σ.B i)).prod (stdGaussian (Vec (σ.middle i)))).real
        {x | x.2 ∈ E x.1} := by
  let π := endTypeLaw (s.params i) (σ.B i)
  let γ := stdGaussian (Vec (σ.middle i))
  have hSet := sectionTypedSet_measurable E hE
  letI := isProbabilityMeasure_endTypeLaw (s.params i) ha (σ.B i)
  rw [measureReal_def, Measure.prod_apply hSet, lintegral_fintype, ENNReal.toReal_sum]
  · simp only [SectionSpec.mass, measureReal_def, ENNReal.toReal_mul, mul_comm]
    rfl
  · intro τ _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end

end Window.Recover
