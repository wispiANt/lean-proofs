module

public import Joined.PoissonCutComponents
public import Joined.PoissonGaussianConvolution
public import Joined.PoissonGaussianStein
public import Joined.PoissonJumpTailStein

@[expose] public section

/-! The exact Gaussian and finite-jump terms of the closed-cut identity. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_cut_gaussian (α : ℝ≥0) (Q : ProbabilityMeasure ℝ) (b : ℝ) :
    poissonCutFirst (poissonGaussianLaw α) Q b =
      -(α:ℝ)*(∫ z, gaussianPDFReal 0 α (b-z) ∂(Q : Measure ℝ)) := by
  let γ := gaussianReal 0 α
  let μ := (Q : Measure ℝ)
  let S : Set (ℝ × ℝ) := {z | z.1+z.2 ≤ b}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hG : Integrable (fun x : ℝ => x) γ :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [poissonCutFirst_eq]
  change (∫ z, S.indicator Prod.fst z ∂γ.prod μ) = _
  rw [integral_prod_symm _ ((hG.comp_fst μ).indicator hS)]
  have he (z : ℝ) : (∫ x, S.indicator Prod.fst (x,z) ∂γ) =
      -(α:ℝ)*gaussianPDFReal 0 α (b-z) := by
    have he : (fun x => S.indicator Prod.fst (x,z)) = (Iic (b-z)).indicator id := by
      funext x
      simp only [S,indicator_apply,mem_setOf_eq,mem_Iic,id_eq]
      simp only [le_sub_iff_add_le]
    rw [he,integral_indicator measurableSet_Iic]
    by_cases hα : α = 0
    · subst α
      rw [NNReal.coe_zero,neg_zero,zero_mul]
      rw [show γ = Measure.dirac 0 from gaussianReal_zero_var 0,
        ← integral_indicator measurableSet_Iic,integral_dirac]
      by_cases hz : (0:ℝ) ∈ Iic (b-z) <;> simp [hz]
    · exact gaussian_truncated_first_moment α hα (b-z)
  simp_rw [he,integral_const_mul]
  rfl

theorem poisson_cut_finite_jump (r : ℝ≥0) (Q R : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) (b : ℝ) :
    let P := poissonCompound r Q
    let c := poissonAddedMean r Q
    let J := poissonLawTranslate P (-c)
    let T := poissonLawTranslate (poissonLawSum R P) (-c)
    poissonCutFirst J R b =
      (r:ℝ)*∫ w, w*((T : Measure ℝ).real (Iic (b-w))-(T : Measure ℝ).real (Iic b))
        ∂(Q : Measure ℝ) := by
  intro P c J T
  let μ := (P : Measure ℝ)
  let ν := (R : Measure ℝ)
  let f (z : ℝ × ℝ) := if z.1+z.2 ≤ b then z.1 else 0
  have hf : Measurable f := by
    change Measurable ({z : ℝ × ℝ | z.1+z.2 ≤ b}.indicator Prod.fst)
    exact measurable_fst.indicator (measurableSet_le (by fun_prop) measurable_const)
  have hm : Measurable (fun x : ℝ => x+(-c)) := by fun_prop
  have he : (J : Measure ℝ).prod ν =
      (μ.prod ν).map (Prod.map (fun x => x+(-c)) id) := by
    rw [← Measure.map_prod_map μ ν hm measurable_id,Measure.map_id]
    rfl
  rw [poissonCutFirst_eq]
  change (∫ z, f z ∂(J : Measure ℝ).prod ν) = _
  rw [he,integral_map (hm.prodMap measurable_id).aemeasurable hf.aestronglyMeasurable]
  let g (z : ℝ × ℝ) := if z.1+z.2-c ≤ b then z.2-c else 0
  have hg : Measurable g := by
    change Measurable ({z : ℝ × ℝ | z.1+z.2-c ≤ b}.indicator (fun z => z.2-c))
    exact (by fun_prop : Measurable (fun z : ℝ × ℝ => z.2-c)).indicator
      (measurableSet_le (by fun_prop) measurable_const)
  have hswap : (μ.prod ν).map Prod.swap = ν.prod μ := Measure.prod_swap
  have h := poisson_finite_jump_tail_stein r Q R hQ b
  change (∫ z, g z ∂ν.prod μ) = _ at h
  rw [← h,← hswap,integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (if z.1+(-c)+z.2 ≤ b then z.1+(-c) else 0) =
      if z.2+z.1-c ≤ b then z.1-c else 0
    simp only [← sub_eq_add_neg,show z.1-c+z.2 = z.2+z.1-c by ring]

end Diffuse
