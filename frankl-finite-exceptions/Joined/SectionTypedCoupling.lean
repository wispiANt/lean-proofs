module

public import Joined.SectionLift
public import Joined.SectionUniformDisintegration

@[expose] public section

/-! The retained coupling with its original uniform row and independent
type–Gaussian marginal, including the discarded types. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

variable {X T : Type*} [Fintype X] [Fintype T] [DecidableEq X] [DecidableEq T]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [MeasurableSpace T] [DiscreteMeasurableSpace T]

theorem section_uniform_probability (A : Finset X) (hA : A.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset A) := by
  classical
  constructor
  have hz : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [Measure.uniformOfFinset_apply,div_eq_mul_inv,
    ENNReal.mul_inv_cancel hz (by finiteness)]

def sectionFiberPMF (A : Finset X) (hA : A.Nonempty) (type : X → T) : PMF T where
  val τ := (Measure.uniformOfFinset A).map type {τ}
  property := by
    let κ := Measure.uniformOfFinset A
    haveI : IsProbabilityMeasure κ := section_uniform_probability A hA
    have hm : Measurable type := Measurable.of_discrete
    haveI : IsProbabilityMeasure (κ.map type) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    convert hasSum_fintype (fun τ => (κ.map type) ({τ} : Set T)) using 1
    symm
    rw [← measure_biUnion_finset]
    · have he : (⋃ τ ∈ (univ : Finset T), ({τ} : Set T)) = Set.univ := by ext x; simp
      rw [he,measure_univ]
    · intro i _ j _ hij
      exact Set.disjoint_singleton.mpr hij
    · exact fun τ _ => measurableSet_singleton τ

theorem sectionFiberPMF_apply (A : Finset X) (hA : A.Nonempty) (type : X → T) (τ : T) :
    sectionFiberPMF A hA type τ = ((A.filter fun x => type x = τ).card : ℝ≥0∞)/A.card := by
  change ((Measure.uniformOfFinset A).map type) {τ} = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage,Set.mem_singleton_iff]

theorem section_typed_joint_bad_coupling {M : ℕ} (A : Finset X) (hA : A.Nonempty)
    (type : X → T) (discard : Finset T) (Bad : T → Set (X × Vec M))
    (hBad : ∀ τ, MeasurableSet (Bad τ)) (b : ℝ≥0∞) (hb : b ≠ ∞)
    (hCouple : ∀ τ ∉ discard, (A.filter fun x => type x = τ).Nonempty →
      ∃ ν : Measure (X × Vec M),
        ν.map Prod.fst = Measure.uniformOfFinset (A.filter fun x => type x = τ) ∧
        ν.map Prod.snd = stdGaussian (Vec M) ∧
        ν (Bad τ) ≤ b) :
    let π := sectionFiberPMF A hA type
    ∃ μ : Measure (T × X × Vec M),
      IsProbabilityMeasure μ ∧
      μ.map (fun x => x.2.1) = Measure.uniformOfFinset A ∧
      μ.map (fun x => (x.1,x.2.2)) = π.toMeasure.prod (stdGaussian (Vec M)) ∧
      μ {x | type x.2.1 ≠ x.1} = 0 ∧
      μ.real {x | x.2 ∈ Bad x.1} ≤ π.toMeasure.real discard+b.toReal := by
  classical
  intro π
  let F (τ : T) := A.filter fun x => type x = τ
  let γ := stdGaussian (Vec M)
  haveI : IsProbabilityMeasure (Measure.uniformOfFinset A) :=
    section_uniform_probability A hA
  have hf (τ : T) (h : ¬ (F τ).Nonempty) : π τ = 0 := by
    rw [show π τ = ((F τ).card:ℝ≥0∞)/A.card from sectionFiberPMF_apply A hA type τ,
      Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    exact ENNReal.zero_div
  have hc (τ : T) : ∃ ν : Measure (X × Vec M),
      IsProbabilityMeasure ν ∧ ν.map Prod.snd = γ ∧
      ((F τ).Nonempty → ν.map Prod.fst = Measure.uniformOfFinset (F τ)) ∧
      (τ ∉ discard → (F τ).Nonempty → ν (Bad τ) ≤ b) := by
    by_cases h : (F τ).Nonempty
    · by_cases hτ : τ ∈ discard
      · letI : IsProbabilityMeasure (Measure.uniformOfFinset (F τ)) :=
          section_uniform_probability (F τ) h
        exact ⟨(Measure.uniformOfFinset (F τ)).prod γ,inferInstance,by simp,fun _ => by simp,
          fun hh _ => (hh hτ).elim⟩
      · obtain ⟨ν,hν₀,hν₁,hf⟩ := hCouple τ hτ h
        have hν : IsProbabilityMeasure ν := by
          apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp
          rw [hν₁]
          infer_instance
        exact ⟨ν,hν,hν₁,fun _ => hν₀,fun _ _ => hf⟩
    · let ν := (Measure.uniformOfFinset A).prod γ
      exact ⟨ν,inferInstance,by simp [ν],fun hh => (h hh).elim,fun _ hh => (h hh).elim⟩
  choose ν hνP hνG hνR hνB using hc
  let μ := sectionTypeMixture π ν
  have hμP : IsProbabilityMeasure μ := sectionTypeMixture_prob π ν hνP
  have hμG : μ.map (fun x => (x.1,x.2.2)) = π.toMeasure.prod γ :=
    sectionTypeMixture_gaussian_marginal π ν γ hνG
  have hRow : μ.map (fun x => x.2.1) = Measure.uniformOfFinset A := by
    ext S hS
    have hm : Measurable (fun x : T × X × Vec M => x.2.1) := by fun_prop
    rw [Measure.map_apply hm hS,sectionTypeMixture_apply _ _ _ (hm hS),section_uniform_partition A type]
    simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro τ _
    have he : ((fun z : X × Vec M => (τ,z)) ⁻¹' ((fun z : T × X × Vec M => z.2.1) ⁻¹' S)) =
        Prod.fst ⁻¹' S := rfl
    rw [he,← Measure.map_apply measurable_fst hS,
      ← sectionFiberPMF_apply A hA type τ]
    by_cases hh : (F τ).Nonempty
    · simp [hνR τ hh,F,π]
    · rw [show sectionFiberPMF A hA type τ = 0 from hf τ hh]
      simp
  have hType : μ {x | type x.2.1 ≠ x.1} = 0 := by
    have hm : MeasurableSet {x : T × X × Vec M | type x.2.1 ≠ x.1} :=
      by
        have hs : {x : T × X × Vec M | type x.2.1 ≠ x.1} =
            ⋃ τ : T, {τ} ×ˢ ({x : X | type x ≠ τ} ×ˢ (Set.univ : Set (Vec M))) := by
          ext x
          simp
        rw [hs]
        exact MeasurableSet.iUnion fun _ => (measurableSet_singleton _).prod
          (MeasurableSet.of_discrete.prod MeasurableSet.univ)
    rw [sectionTypeMixture_apply _ _ _ hm]
    apply Finset.sum_eq_zero
    intro τ _
    by_cases hh : (F τ).Nonempty
    · change π τ * ν τ (Prod.fst ⁻¹' {x : X | type x ≠ τ}) = _
      rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete,hνR τ hh,
        Measure.uniformOfFinset_apply]
      have he : (F τ).filter (· ∈ {x : X | type x ≠ τ}) = ∅ := by
        ext x
        simp [F]
      have hz : (Measure.uniformOfFinset (F τ)) {x | type x ≠ τ} = 0 := by
        simp only [Measure.uniformOfFinset_apply]
        simp [F]
      rw [Measure.uniformOfFinset_apply] at hz
      rw [hz,mul_zero]
    · rw [hf τ hh,zero_mul]
  let discard' := discard ∪ univ.filter fun τ => ¬ (F τ).Nonempty
  have hν' (τ : T) (hτ : τ ∉ discard') :
      ν τ (Bad τ) ≤ b := by
    have hh : τ ∉ discard ∧ (F τ).Nonempty := by
      simpa only [discard',Finset.mem_union,mem_filter,Finset.mem_univ,true_and,not_or,not_not] using hτ
    exact hνB τ hh.1 hh.2
  have hDisc : π.toMeasure discard' = π.toMeasure discard := by
    have hp : π.toMeasure (↑(univ.filter fun τ => ¬ (F τ).Nonempty) : Set T) = 0 := by
      rw [π.toMeasure_apply_finset]
      exact sum_eq_zero fun τ hτ => hf τ (mem_filter.mp hτ).2
    change π.toMeasure (↑(discard ∪ univ.filter fun τ => ¬ (F τ).Nonempty) : Set T) = _
    rw [Finset.coe_union]
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hp,add_zero])
    · exact measure_mono Set.subset_union_left
  have hMass := sectionTypeMixture_failure π ν Bad hBad discard' b hνP hν'
  rw [hDisc] at hMass
  refine ⟨μ,hμP,hRow,hμG,hType,?_⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hb⟩) hMass
  rwa [ENNReal.toReal_add (measure_ne_top _ _) hb] at h

end Diffuse
