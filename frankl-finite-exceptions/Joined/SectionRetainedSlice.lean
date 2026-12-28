module

public import Joined.SectionConditionalBridge
public import Joined.SectionTypedCoupling

@[expose] public section

/-! The conditional middle coupling lifted back to the full typed row. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem section_uniform_slice_eq {M k : ℕ} (μ : Measure (Finset (Fin M)))
    [IsProbabilityMeasure μ] (hμ : IsUniformSlice (k := k) μ) :
    μ = Measure.uniformOfFinset (slice M k) := by
  classical
  apply Measure.ext_of_singleton
  intro U
  rw [Measure.uniformOfFinset_apply_singleton]
  by_cases hU : U ∈ slice M k
  · rw [if_pos hU,hμ.2 U hU]
    have he : (slice M k).card = M.choose k := by
      unfold slice
      simp
    rw [he,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by
      rw [← he]
      exact card_pos.mpr ⟨U,hU⟩)),ENNReal.ofReal_natCast,ENNReal.ofReal_one,one_div]
  · rw [if_neg hU]
    have hS : MeasurableSet (↑(slice M k) : Set (Finset (Fin M))) := MeasurableSet.of_discrete
    have hzero : μ (↑(slice M k) : Set (Finset (Fin M)))ᶜ = 0 := by
      rw [measure_compl hS (measure_ne_top _ _),hμ.1,measure_univ,tsub_self]
    exact measure_mono_null (singleton_subset_iff.mpr hU) hzero

theorem section_lift_typed_row {X T : Type*} [Fintype X] [DecidableEq X] [DecidableEq T]
    [MeasurableSpace (Finset X)] [DiscreteMeasurableSpace (Finset X)]
    {M d j : ℕ} (type : Finset X → T) (τ : T) (hj : j ≤ d)
    (hType : ∀ U, type U = τ → U.card = j)
    (hNonempty : (sectionTypedSlice (Y := Fin M) type τ d).Nonempty)
    (ν : Measure (Finset (Fin M) × Vec M))
    (hν₀ : IsUniformSlice (k := d-j) (ν.map Prod.fst))
    (hν₁ : ν.map Prod.snd = stdGaussian (Vec M)) :
    ∃ μ : Measure (Finset (X ⊕ Fin M) × Vec M),
      IsProbabilityMeasure μ ∧
      μ.map Prod.fst = Measure.uniformOfFinset (sectionTypedSlice type τ d) ∧
      μ.map Prod.snd = stdGaussian (Vec M) ∧
      μ.map (fun z => (z.1.toRight,z.2)) = ν := by
  classical
  let A := sectionTypedSlice (Y := Fin M) type τ d
  let E := sectionEndTypeFiber type τ j
  let B := ((univ : Finset (Fin M)).powersetCard (d-j))
  let η := Measure.uniformOfFinset E
  let m := sectionLift η ν
  let f (z : (Finset X × Finset (Fin M)) × Vec M) := (Finset.sumEquiv.symm z.1,z.2)
  let μ := m.map f
  letI : IsProbabilityMeasure ν := bridge_joint_probability ν hν₁
  letI : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have he : A.map Finset.sumEquiv.toEquiv.toEmbedding = E.product B :=
    section_type_fiber_product type τ d j hj hType
  have hEB : (E.product B).Nonempty := he ▸ hNonempty.map
  have hE : E.Nonempty := by obtain ⟨p,hp⟩ := hEB; exact ⟨p.1,(mem_product.mp hp).1⟩
  letI : IsProbabilityMeasure η := section_uniform_probability E hE
  have hm : Measurable f := (Measurable.of_discrete.comp measurable_fst).prodMk measurable_snd
  let g (z : Finset (X ⊕ Fin M) × Vec M) := (z.1.toRight,z.2)
  have hg : Measurable g :=
    ((Measurable.of_discrete : Measurable (Finset.toRight : Finset (X ⊕ Fin M) → Finset (Fin M))).comp
      measurable_fst).prodMk measurable_snd
  have hMid : μ.map g = ν := by
    rw [show μ = m.map f from rfl,Measure.map_map hg hm]
    have hcomp : g ∘ f =
        (fun z => (z.1.2,z.2)) := by
      funext z
      have h := Finset.sumEquiv.apply_symm_apply z.1
      exact Prod.ext (congrArg Prod.snd h) rfl
    rw [hcomp,sectionLift_middle_gaussian]
  have hProb : IsProbabilityMeasure μ := by
    apply (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mp
    rw [hMid]
    infer_instance
  refine ⟨μ,hProb,?_,?_,hMid⟩
  · have hP := section_uniform_sumEquiv_product type τ d j hj hType hNonempty
    have hrow : m.map Prod.fst = η.prod (Measure.uniformOfFinset B) := by
      rw [sectionLift_row,section_uniform_slice_eq _ hν₀]
      rfl
    have hS : Measurable (Finset.sumEquiv.symm : Finset X × Finset (Fin M) → Finset (X ⊕ Fin M)) :=
      Measurable.of_discrete
    rw [show μ = m.map f from rfl,Measure.map_map measurable_fst hm]
    change m.map (Finset.sumEquiv.symm ∘ Prod.fst) = _
    rw [← Measure.map_map hS measurable_fst,hrow,← hP,Measure.map_map hS Measurable.of_discrete]
    rw [show ((Finset.sumEquiv.symm : Finset X × Finset (Fin M) → _) ∘ Finset.sumEquiv) = id from
      funext Finset.sumEquiv.symm_apply_apply,Measure.map_id]
  · rw [← hν₁,← hMid,Measure.map_map measurable_snd hg]
    rfl

end Diffuse
