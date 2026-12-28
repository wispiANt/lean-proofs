module

public import Joined.SectionConditionalBridge
public import Joined.SectionTypeMixture

@[expose] public section

/-! Lifting a middle-slice coupling by its independent conditional end
row. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

def sectionLift (η : Measure A) (μ : Measure (X × Y)) : Measure ((A × X) × Y) :=
  (η.prod μ).map (fun z => ((z.1,z.2.1),z.2.2))

theorem sectionLift_row (η : Measure A) (μ : Measure (X × Y)) [SFinite μ] :
    (sectionLift η μ).map Prod.fst = η.prod (μ.map Prod.fst) := by
  unfold sectionLift
  have hm : Measurable (fun z : A × (X × Y) => ((z.1,z.2.1),z.2.2)) := by fun_prop
  rw [Measure.map_map measurable_fst hm]
  have h := Measure.map_prod_map η μ measurable_id measurable_fst
  rw [Measure.map_id] at h
  exact h.symm

theorem sectionLift_middle_gaussian (η : Measure A) [IsProbabilityMeasure η]
    (μ : Measure (X × Y)) [SFinite μ] :
    (sectionLift η μ).map (fun z => (z.1.2,z.2)) = μ := by
  unfold sectionLift
  have hm : Measurable (fun z : A × (X × Y) => ((z.1,z.2.1),z.2.2)) := by fun_prop
  rw [Measure.map_map (by fun_prop) hm]
  change (η.prod μ).map Prod.snd = _
  simp

theorem sectionLift_gaussian (η : Measure A) [IsProbabilityMeasure η]
    (μ : Measure (X × Y)) [SFinite μ] :
    (sectionLift η μ).map Prod.snd = μ.map Prod.snd := by
  conv_rhs => rw [← sectionLift_middle_gaussian η μ,Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem sectionLift_failure (η : Measure A) [IsProbabilityMeasure η]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (D : Set (A × X)) (D' : Set X) (E : Set Y)
    (hD : ∀ z ∈ D, z.2 ∈ D') (hD' : MeasurableSet D') (hE : MeasurableSet E) :
    (sectionLift η μ).real {z | z.1 ∈ D ∧ z.2 ∉ E} ≤ μ.real {z | z.1 ∈ D' ∧ z.2 ∉ E} := by
  let F : Set (X × Y) := D' ×ˢ Eᶜ
  let F' : Set ((A × X) × Y) := (fun z => (z.1.2,z.2)) ⁻¹' F
  have hFm : MeasurableSet F := hD'.prod hE.compl
  have h : {z : (A × X) × Y | z.1 ∈ D ∧ z.2 ∉ E} ⊆ F' := fun _ hz => ⟨hD _ hz.1,hz.2⟩
  have hm : (sectionLift η μ).real F' = μ.real F := by
    rw [measureReal_def,← Measure.map_apply (by fun_prop) hFm,sectionLift_middle_gaussian]
    rfl
  letI : IsProbabilityMeasure (sectionLift η μ) := by
    apply (Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun z : (A × X) × Y => (z.1.2,z.2)) by fun_prop).aemeasurable).mp
    rw [sectionLift_middle_gaussian]
    infer_instance
  exact (measureReal_mono h).trans_eq hm

end Diffuse
