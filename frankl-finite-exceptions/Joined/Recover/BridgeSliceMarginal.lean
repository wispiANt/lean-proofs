module

public import Joined.Recover.LogWidthTransfer
public import Joined.Recover.SectionData

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Diffuse
open scoped ENNReal symmDiff

namespace Window.Recover

theorem uniform_bridge_slice_marginal (a : Parameters) (ha : a.Valid)
    (ν : Measure (Row a.n)) [IsProbabilityMeasure ν]
    (hν : IsUniformSlice (k := a.d) ν) : ν = sliceMeasure a := by
  have hSlice : Diffuse.slice a.n a.d = Window.slice a.n a.d := rfl
  have hCompl : ν ((Window.slice a.n a.d : Set (Row a.n))ᶜ) = 0 := by
    have h := hν.1
    rw [hSlice] at h
    rw [measure_compl (by exact MeasurableSet.of_discrete) (by finiteness),h,measure_univ,tsub_self]
  apply Measure.ext_of_singleton
  intro X
  by_cases hx : X ∈ Window.slice a.n a.d
  · have h := hν.2 X (hSlice.symm ▸ hx)
    unfold sliceMeasure
    rw [Measure.uniformOfFinset_apply_singleton_of_mem hx,h]
    have hCard : (Window.slice a.n a.d).card = a.n.choose a.d := by
      simp [Window.slice,card_powersetCard]
    have hp : (0 : ℝ) < a.n.choose a.d := by
      exact_mod_cast Nat.choose_pos ((Nat.le_add_left _ _).trans ha.2.2)
    rw [hCard,one_div,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast]
  · unfold sliceMeasure
    rw [Measure.uniformOfFinset_apply_singleton,if_neg hx]
    exact measure_mono_null (Set.singleton_subset_iff.mpr hx) hCompl

/-- For a family on a uniform slice, cardinality and probability are
related by the same binomial normalization on every subset. -/
theorem slice_measure_card (a : Parameters) (D : Family a.n) (hD : D ⊆ Window.slice a.n a.d) :
    sliceFamilyMass a D = (D.card : ℝ)/(a.n.choose a.d) := by
  classical
  unfold sliceFamilyMass sliceMeasure
  have hCard : (Window.slice a.n a.d).card = a.n.choose a.d := by
    simp [Window.slice,card_powersetCard]
  simp only [Measure.real,Measure.uniformOfFinset_apply,ENNReal.toReal_div,ENNReal.toReal_natCast,hCard]
  congr 2
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_coe]
  exact ⟨fun h => h.2,fun h => ⟨hD h,h⟩⟩

theorem bridge_family_symmDiff_mass (a : Parameters) (D C : Family a.n)
    (hD : D ⊆ Window.slice a.n a.d) (hC : C ⊆ Window.slice a.n a.d)
    (μ : Measure (Row a.n × Vec a.n)) (hMap : μ.map Prod.fst = sliceMeasure a) :
    μ.real ((Prod.fst ⁻¹' (D : Set (Row a.n))) ∆ (Prod.fst ⁻¹' (C : Set (Row a.n)))) =
      (relDistance D C : ℝ)/(a.n.choose a.d) := by
  let S := (D \ C) ∪ (C \ D)
  let f : Row a.n × Vec a.n → Row a.n := Prod.fst
  have he : ((f ⁻¹' (D : Set (Row a.n))) ∆ (f ⁻¹' (C : Set (Row a.n)))) =
      f ⁻¹' (S : Set (Row a.n)) := by
    ext x
    simp [S,symmDiff_def]
  change μ.real ((f ⁻¹' (D : Set (Row a.n))) ∆ (f ⁻¹' (C : Set (Row a.n)))) = _
  rw [he]
  have hF : Measurable f := measurable_fst
  have heq : μ.real (f ⁻¹' (S : Set (Row a.n))) = (sliceMeasure a).real (S : Set (Row a.n)) := by
    unfold Measure.real
    rw [← Measure.map_apply hF MeasurableSet.of_discrete]
    change (μ.map Prod.fst _).toReal = _
    rw [hMap]
  rw [heq]
  have hS : S ⊆ Window.slice a.n a.d := union_subset (sdiff_subset.trans hD) (sdiff_subset.trans hC)
  exact slice_measure_card a S hS

end Window.Recover
