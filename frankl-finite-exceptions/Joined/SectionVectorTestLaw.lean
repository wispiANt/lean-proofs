module

public import Joined.BridgeDirections
public import Joined.SectionActualTest
public import Joined.SectionHalfspaceMoment

@[expose] public section

/-! The score on the type–Gaussian product has the scalar test law. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem section_vector_test_map {T ι : Type*} [MeasurableSpace T] [Fintype ι] {M : ℕ}
    (π : Measure T) [IsProbabilityMeasure π] (counts : T → ι → ℝ) (hc : Measurable counts)
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : Vec M) (a : ℝ) :
    let μ : ProbabilityMeasure (ι → ℝ) :=
      ⟨π.map counts,(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance⟩
    let z := sectionCountScore rate b ∘ counts
    (π.prod (stdGaussian (Vec M))).real (sectionTestSet z v a) =
      cdf (sectionActualTest rate b ((‖v‖^2).toNNReal) μ : Measure ℝ) a := by
  intro μ z
  let L (g : Vec M) := ⟪v,g⟫
  have hL : Measurable L := (innerSL ℝ v).continuous.measurable
  let γ := stdGaussian (Vec M)
  let Q := π.prod γ
  let F (p : (ι → ℝ) × ℝ) := sectionCountScore rate b p.1+p.2
  have hF : Measurable F := ((sectionCountScore_measurable rate b).comp measurable_fst).add measurable_snd
  have hg : Measurable (Prod.map counts L) := hc.prodMap hL
  have hDist : γ.map L = gaussianReal 0 ((‖v‖^2).toNNReal) := by
    change (stdGaussian (Vec M)).map (innerSL ℝ v) = _
    rw [IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian,integral_strongDual_stdGaussian,innerSL_apply_norm]
  have hMap : (sectionActualTest rate b ((‖v‖^2).toNNReal) μ : Measure ℝ) =
      Q.map (F ∘ Prod.map counts L) := by
    change ((π.map counts).prod (gaussianReal 0 ((‖v‖^2).toNNReal))).map F = _
    rw [← hDist,Measure.map_prod_map π γ hc hL,Measure.map_map hF hg]
  rw [cdf_eq_real,hMap]
  simp only [measureReal_def]
  rw [Measure.map_apply (hF.comp hg) measurableSet_Iic]
  rfl

end Diffuse
