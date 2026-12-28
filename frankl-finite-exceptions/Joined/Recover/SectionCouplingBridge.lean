module

public import Joined.Recover.SectionMassBridge

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal

namespace Window.Recover

noncomputable section

/-- Pull a checked coupling in split coordinates back to the original
uniform row and its canonical retained type. -/
theorem section_coupling_pullback {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n)
    (hr : 0 < (s.params i).r) (hd : (s.params i).d ≤ (s.params i).n)
    (hcap : 4*σ.B i ≤ 2*σ.B i*(s.params i).r)
    (μ : Measure (SectionJointSpace (s.params i) (σ.B i)))
    (hRow : μ.map (fun z => z.2.1) = Measure.uniformOfFinset (sectionUniformSet (s.params i) (σ.B i)))
    (hLaw : μ.map (fun z => (z.1,z.2.2)) =
      (sectionTypeLaw (s.params i) hr hd (σ.B i)).toMeasure.prod (stdGaussian (Vec (σ.middle i))))
    (hAgree : μ {z | sectionCanonicalType (s.params i) hr (σ.B i) z.2.1.toLeft ≠ z.1} = 0) :
    let ν := μ.map (fun z => (z.2.1.map (sectionLayout hEnds).toEmbedding,z.2.2))
    σ.coupled i ν ∧ σ.couplingError i ν =
      μ.real {z | z.2.1 ∈ sectionSplitFamily (s.params i) (σ.B i) (s.family i) ∧
        z.2.2 ∉ sectionTypedGaussian (sectionCanonicalType (s.params i) hr (σ.B i)) sectionDiscardTypes
          (sectionSplitFamily (s.params i) (σ.B i) (s.family i))
          (fun t => (((s.params i).d-sectionTypeSize t:ℕ):ℝ)/(σ.middle i))
          (g4Sigma (s.params i)) (sectionEdgeError (σ.middle i) (s.params i).r (σ.S i) σ.C₀) z.1} := by
  classical
  let a := s.params i
  let e := sectionLayout hEnds
  let f : SectionJointSpace a (σ.B i) → Row a.n × Vec (σ.middle i) :=
    fun z => (z.2.1.map e.toEmbedding,z.2.2)
  let G : SectionJointSpace a (σ.B i) → SectionCellType (σ.B i) a.r × Vec (σ.middle i) :=
    fun z => (z.1,z.2.2)
  let t := sectionCanonicalType a hr (σ.B i)
  let E₀ := sectionTypedGaussian t sectionDiscardTypes
    (sectionSplitFamily a (σ.B i) (s.family i))
    (fun u => ((a.d-sectionTypeSize u:ℕ):ℝ)/σ.middle i)
    (g4Sigma a) (sectionEdgeError (σ.middle i) a.r (σ.S i) σ.C₀)
  let decode := Function.invFun (section_widenType hcap)
  have hdecode := Function.leftInverse_invFun (section_widenType_injective hcap)
  have hf : Measurable f := by
    unfold f
    have hm : Measurable (fun X : SectionRowSpace a (σ.B i) => X.map e.toEmbedding) :=
      Measurable.of_discrete
    exact (hm.comp measurable_snd.fst).prodMk measurable_snd.snd
  have hG : Measurable G := measurable_fst.prodMk measurable_snd.snd
  have hA : ∀ᵐ z ∂μ, t z.2.1.toLeft = z.1 := by
    rw [ae_iff]
    exact hAgree
  have hsplit (z : SectionJointSpace a (σ.B i)) :
      (z.2.1.map e.toEmbedding).map e.symm.toEmbedding = z.2.1 :=
    e.finsetCongr.symm_apply_apply z.2.1
  have hType (z : SectionJointSpace a (σ.B i)) :
      t z.2.1.toLeft = section_widenType hcap (rowEndType a.r (σ.B i) (f z).1) := by
    have h := section_rowType_split hEnds hr hcap (f z).1
    change t (((f z).1.map e.symm.toEmbedding).toLeft) = _ at h
    rwa [show (f z).1.map e.symm.toEmbedding = z.2.1 from hsplit z] at h
  have hdec : ∀ᵐ z ∂μ, rowEndType a.r (σ.B i) (f z).1 = decode z.1 := by
    filter_upwards [hA] with z hz
    rw [← hz, hType z]
    exact (hdecode _).symm
  let rowType := fun x : Row a.n × Vec (σ.middle i) => (rowEndType a.r (σ.B i) x.1,x.2)
  have hrt : Measurable rowType := by
    unfold rowType
    exact ((Measurable.of_discrete (f := rowEndType a.r (σ.B i))).comp measurable_fst).prodMk measurable_snd
  intro ν
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (μ.map f).map Prod.fst = sliceMeasure a
    rw [Measure.map_map measurable_fst hf,
      show Prod.fst ∘ f = (fun X => X.map e.toEmbedding) ∘ (fun z => z.2.1) from rfl,
      ← Measure.map_map Measurable.of_discrete measurable_snd.fst, hRow]
    exact section_uniform_map_equiv e a.d
  · have hm : Measurable (Prod.map decode (id : Vec (σ.middle i) → Vec (σ.middle i))) :=
      Measurable.of_discrete.prodMap measurable_id
    change (μ.map f).map rowType = _
    rw [Measure.map_map hrt hf]
    have hEq : (rowType ∘ f) =ᵐ[μ] (Prod.map decode id ∘ G) :=
      hdec.mono fun z hz => Prod.ext hz rfl
    have hLaw' : μ.map G =
        (sectionTypeLaw a hr hd (σ.B i)).toMeasure.prod (stdGaussian (Vec (σ.middle i))) := hLaw
    rw [Measure.map_congr hEq, ← Measure.map_map hm hG, hLaw',
      ← section_widen_law a (σ.B i) hEnds hr hd hcap, ← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete, hdecode.comp_eq_id,
      Measure.map_id, Measure.map_id]
  · let A : Set (Row a.n × Vec (σ.middle i)) :=
      {x | x.1 ∈ s.family i ∧ x.2 ∉ σ.carrier₀ i (rowEndType a.r (σ.B i) x.1)}
    have hAm : MeasurableSet A := by
      change MeasurableSet (Prod.fst ⁻¹' (s.family i : Set (Row a.n)) ∩
        (rowType ⁻¹' {x | x.2 ∈ σ.carrier₀ i x.1})ᶜ)
      exact (MeasurableSet.of_discrete.preimage measurable_fst).inter
        ((sectionTypedSet_measurable (σ.carrier₀ i) fun u =>
          (section_carrier₀_closed σ i u).measurableSet).preimage hrt).compl
    change (μ.map f).real A = _
    rw [map_measureReal_apply hf hAm, measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [hA] with z hz
    have hFamily : (f z).1 ∈ s.family i ↔ z.2.1 ∈ sectionSplitFamily a (σ.B i) (s.family i) := by
      unfold sectionSplitFamily
      rw [dif_pos hEnds, Finset.mem_image]
      constructor
      · exact fun hmem => ⟨(f z).1,hmem,hsplit z⟩
      · rintro ⟨X,hX,hEq⟩
        have he : (f z).1 = X := e.finsetCongr.symm.injective ((hsplit z).trans hEq.symm)
        rwa [he]
    change ((f z).1 ∈ s.family i ∧ _ ∉ σ.carrier₀ i _) ↔ (_ ∈ _ ∧ _ ∉ E₀ _)
    rw [hFamily, section_carrier₀_split σ i hEnds hr hcap, ← hType z, hz]
    rfl

end

end Window.Recover
