module

public import Joined.PoissonLawExistence

@[expose] public section

/-! Algebra of the centered jump laws used to add and remove components. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

theorem poisson_jump_law_unique {κ : Measure ℝ} {P Q : ProbabilityMeasure ℝ}
    (hP : IsJumpLaw κ P) (hQ : IsJumpLaw κ Q) : P = Q := by
  letI : IsProbabilityMeasure (P : Measure ℝ) := P.prop
  letI : IsProbabilityMeasure (Q : Measure ℝ) := Q.prop
  apply Subtype.ext
  change (P : Measure ℝ) = (Q : Measure ℝ)
  apply Measure.ext_of_complexMGF_id_eq
  have hm : mgf id (P : Measure ℝ) = mgf id (Q : Measure ℝ) := funext fun t =>
    (hP t).2.trans (hQ t).2.symm
  have hdom : integrableExpSet id (P : Measure ℝ) = univ :=
    Set.eq_univ_of_forall fun t => (hP t).1
  funext t
  apply eqOn_complexMGF_of_mgf hm
  simp [hdom]

def poissonLawSum (P Q : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨((P : Measure ℝ).prod (Q : Measure ℝ)).map (fun x : ℝ × ℝ => x.1+x.2),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

theorem poissonLawSum_mgf (P Q : ProbabilityMeasure ℝ) (t : ℝ)
    (hP : Integrable (fun x : ℝ => Real.exp (t*x)) (P : Measure ℝ))
    (hQ : Integrable (fun x : ℝ => Real.exp (t*x)) (Q : Measure ℝ)) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (poissonLawSum P Q : Measure ℝ) ∧
    mgf id (poissonLawSum P Q : Measure ℝ) t =
      mgf id (P : Measure ℝ) t * mgf id (Q : Measure ℝ) t := by
  have hm : Measurable (fun x : ℝ × ℝ => x.1+x.2) := by fun_prop
  have he (p : ℝ × ℝ) :
      Real.exp (t*(p.1+p.2)) = Real.exp (t*p.1)*Real.exp (t*p.2) := by
    rw [mul_add,Real.exp_add]
  constructor
  · change Integrable (fun x : ℝ => Real.exp (t*x)) (Measure.map _ _)
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    change Integrable (fun p : ℝ × ℝ => Real.exp (t*(p.1+p.2))) _
    simp_rw [he]
    exact hP.mul_prod hQ
  · change (∫ x, Real.exp (t*x) ∂(Measure.map (fun p : ℝ × ℝ => p.1+p.2) ((P : Measure ℝ).prod (Q : Measure ℝ)))) = _
    rw [integral_map hm.aemeasurable (by fun_prop)]
    change (∫ p : ℝ × ℝ, Real.exp (t*(p.1+p.2)) ∂(P : Measure ℝ).prod (Q : Measure ℝ)) = _
    simp_rw [he]
    exact integral_prod_mul (fun x : ℝ => Real.exp (t*x)) (fun x : ℝ => Real.exp (t*x))

theorem poisson_jump_law_add (κ η : Measure ℝ) [IsFiniteMeasure κ] [IsFiniteMeasure η]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (hη : η (Icc (-1:ℝ) 1)ᶜ = 0)
    (P Q : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P) (hQ : IsJumpLaw η Q) :
    IsJumpLaw (κ+η) (poissonLawSum P Q) := by
  intro t
  obtain ⟨hI,h⟩ := poissonLawSum_mgf P Q t (hP t).1 (hQ t).1
  refine ⟨hI,?_⟩
  change mgf id (poissonLawSum P Q : Measure ℝ) t = _
  have hp : mgf id (P : Measure ℝ) t = _ := (hP t).2
  have hq : mgf id (Q : Measure ℝ) t = _ := (hQ t).2
  rw [h,hp,hq,← Real.exp_add]
  congr 1
  let L (w : ℝ) := ∫ y in (0:ℝ)..1, (1-y)*Real.exp (t*y*w)
  have hκ' : Integrable L κ := poisson_jumpKernel_integrable κ t hκ
  have hη' : Integrable L η := poisson_jumpKernel_integrable η t hη
  change t^2*(∫ w, L w ∂κ)+t^2*(∫ w, L w ∂η) = t^2*(∫ w, L w ∂(κ+η))
  rw [integral_add_measure hκ' hη',mul_add]

theorem poissonLawSum_closed_tail (P Q : ProbabilityMeasure ℝ) (b : ℝ) :
    (poissonLawSum P Q : Measure ℝ).real (Iic b) =
      ∫ z, (P : Measure ℝ).real (Iic (b-z)) ∂(Q : Measure ℝ) := by
  let A : Set (ℝ × ℝ) := {p | p.1+p.2 ≤ b}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hm : Measurable (fun p : ℝ × ℝ => p.1+p.2) := by fun_prop
  change (((P : Measure ℝ).prod (Q : Measure ℝ)).map (fun p => p.1+p.2)).real (Iic b) = _
  rw [measureReal_def,Measure.map_apply hm measurableSet_Iic,← measureReal_def]
  change ((P : Measure ℝ).prod (Q : Measure ℝ)).real A = _
  rw [← integral_indicator_one hA,integral_prod_symm]
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (∫ x, A.indicator (fun _ => (1:ℝ)) (x,z) ∂(P : Measure ℝ)) = _
      have h : (fun x : ℝ => A.indicator (fun _ => (1:ℝ)) (x,z)) =
          (Iic (b-z)).indicator (fun _ => 1) := by
        funext x
        have he : (x,z) ∈ A ↔ x ∈ Iic (b-z) := by
          change x+z ≤ b ↔ x ≤ b-z
          exact le_sub_iff_add_le.symm
        by_cases hx : x ∈ Iic (b-z)
        · simp [indicator_of_mem (he.mpr hx),indicator_of_mem hx]
        · simp [indicator_of_notMem (he.not.mpr hx),indicator_of_notMem hx]
      rw [h]
      exact integral_indicator_one measurableSet_Iic
  · exact (integrable_const (1:ℝ)).indicator hA

end Diffuse
