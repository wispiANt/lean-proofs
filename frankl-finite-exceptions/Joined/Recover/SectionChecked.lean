module

public import Joined.Recover.SectionCouplingBridge

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal

namespace Window.Recover

noncomputable section

private theorem section_independent_coupled {s : Sequence} (σ : SectionSpec s) (i : ℕ) :
    σ.coupled i ((sliceMeasure (s.params i)).prod (stdGaussian (Vec (σ.middle i)))) := by
  unfold SectionSpec.coupled endTypeLaw
  constructor
  · simp
  · have h := (Measure.map_prod_map (sliceMeasure (s.params i)) (stdGaussian (Vec (σ.middle i)))
        (Measurable.of_discrete (f := rowEndType (s.params i).r (σ.B i))) measurable_id).symm
    rw [Measure.map_id] at h
    exact h

private theorem section_mass_from_error {s : Sequence} (hs : s.Base) (σ : SectionSpec s) (i : ℕ)
    (ν : Measure (Row (s.params i).n × Vec (σ.middle i))) (hν : σ.coupled i ν) :
    sliceFamilyMass (s.params i) (s.family i) ≤
      σ.mass i (σ.carrier₀ i)+σ.couplingError i ν := by
  let D : Set (Row (s.params i).n × Vec (σ.middle i)) := {x | x.1 ∈ s.family i}
  let G := fun x : Row (s.params i).n × Vec (σ.middle i) =>
    (rowEndType (s.params i).r (σ.B i) x.1,x.2)
  let E : Set (EndType (σ.B i) × Vec (σ.middle i)) := {x | x.2 ∈ σ.carrier₀ i x.1}
  have hE := sectionTypedSet_measurable (σ.carrier₀ i) fun u =>
    (section_carrier₀_closed σ i u).measurableSet
  have hG : Measurable G := by
    unfold G
    exact ((Measurable.of_discrete (f := rowEndType (s.params i).r (σ.B i))).comp measurable_fst).prodMk
      measurable_snd
  haveI : IsProbabilityMeasure (sliceMeasure (s.params i)) :=
    isProbabilityMeasure_sliceMeasure (s.params i) (hs.1 i).1
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (hν.1.symm ▸ inferInstanceAs (IsProbabilityMeasure (sliceMeasure (s.params i))))
  have hD : ν.real D = sliceFamilyMass (s.params i) (s.family i) := by
    change ν.real (Prod.fst ⁻¹' (s.family i : Set (Row (s.params i).n))) = _
    rw [← map_measureReal_apply measurable_fst MeasurableSet.of_discrete, hν.1]
    rfl
  have hM : ν.real (G ⁻¹' E) = σ.mass i (σ.carrier₀ i) := by
    rw [← map_measureReal_apply hG hE, hν.2,
      section_mass_eq_product σ i (hs.1 i).1 _ (fun u => (section_carrier₀_closed σ i u).measurableSet)]
  rw [← hD, ← hM]
  change ν.real D ≤ ν.real (G ⁻¹' E) + ν.real (D \ (G ⁻¹' E))
  linarith only [le_measureReal_sdiff (μ := ν) (s₁ := D) (s₂ := G ⁻¹' E)]

theorem section_lemma_checked : SectionLemmaAt sectionCoverageConstant := by
  intro s hs σ hC hscale
  obtain ⟨hCour,hTrans⟩ := section_translation hs σ hscale
  refine ⟨hCour,hTrans,section_witness hs σ hscale,?_,section_carrier_add σ⟩
  intro hLarge
  have hGeom := section_geometry hs σ hscale
  have hBridgeGeom : ∀ᶠ i in atTop, let a := s.params i
      8 ≤ a.r ∧ 0 < a.n ∧ 0 < a.d ∧ a.d ≤ a.n ∧ 32*σ.B i ≤ a.d ∧
      4*σ.B i*a.r ≤ a.n ∧ 1/(a.r:ℝ) ≤ a.p ∧ a.p ≤ (3/2)/(a.r:ℝ) ∧
      1 ≤ Real.log (2+(σ.S i:ℝ)) := hGeom.mono fun _ hi =>
    ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨μ,_,hμLaw,hμG⟩ := section_sequence_coupling s hs σ.B σ.S hBridgeGeom
  let δ (i : ℕ) := if σ.B i = 0 then 0 else Real.exp (-(σ.B i:ℝ)/7)
  let β (i : ℕ) := δ i+sectionCoverageConstant*Real.exp (-Real.log (2+(σ.S i:ℝ)))+
    4096*(σ.B i:ℝ)^2/(s.params i).d+δ i
  have hgood : ∀ᶠ i in atTop, ∃ ν, σ.coupled i ν ∧ σ.couplingError i ν ≤ β i := by
    filter_upwards [hμG,hGeom] with i hμi hi
    obtain ⟨hr,_,_,hd,_,hend,_,_,_,_,_,_⟩ := hi
    have hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))).trans hend
    have hcap : 4*σ.B i ≤ 2*σ.B i*(s.params i).r := by
      have hprod := Nat.mul_le_mul_left (2*σ.B i) (show 2 ≤ (s.params i).r by omega)
      convert hprod using 1 <;> ring
    obtain ⟨hLaw,hErr⟩ := section_coupling_pullback σ i hEnds (by omega) hd hcap
      (μ i) hμi.1 (hμLaw i) hμi.2.1
    refine ⟨_, hLaw, ?_⟩
    rw [hErr, hC]
    exact hμi.2.2.2
  have hfam (i : ℕ) : ∃ ν, σ.coupled i ν ∧
      ((∃ m, σ.coupled i m ∧ σ.couplingError i m ≤ β i) → σ.couplingError i ν ≤ β i) := by
    by_cases h : ∃ m, σ.coupled i m ∧ σ.couplingError i m ≤ β i
    · exact h.elim fun m hm => ⟨m,hm.1,fun _ => hm.2⟩
    · exact ⟨_,section_independent_coupled σ i,fun hf => (h hf).elim⟩
  choose ν hν hBound using hfam
  have hδ := section_discard_limit σ.B (hLarge.imp (fun h => funext h) id)
  have hGrow₀ : Tendsto (fun i => (σ.B i:ℝ)^2/(s.params i).d) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Sequence.theta_pos hs i).le)) hscale.2.2.2.2
  have hPos : Tendsto (fun i => 2+(σ.S i:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num))
      (tendsto_natCast_atTop_atTop.comp hscale.1)
  have he : Tendsto (fun i => Real.exp (-Real.log (2+(σ.S i:ℝ)))) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hPos).congr (fun i => ?_)
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    rfl
  have hβ : Tendsto β atTop (𝓝 0) := by
    have h := ((hδ.add (he.const_mul sectionCoverageConstant)).add
      (hGrow₀.const_mul 4096)).add hδ
    simpa only [mul_zero,add_zero,mul_div_assoc, β] using h
  have hErr : Tendsto (fun i => σ.couplingError i (ν i)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hgood.mono fun i hi => hBound i hi) hβ
  let e₂ (i : ℕ) := Real.sqrt (Real.exp (‖σ.translation i‖^2)-1)
  refine ⟨⟨ν,hν,hErr⟩, (fun i => σ.couplingError i (ν i)), e₂, hErr, ?_, ?_⟩
  · have h := ((hTrans.pow 2).rexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
    simpa only [zero_pow (by decide : 2 ≠ 0), Real.exp_zero, sub_self, Real.sqrt_zero, e₂] using h
  · exact Eventually.of_forall fun i => ⟨section_mass_from_error hs σ i (ν i) (hν i),
      by dsimp [e₂]; linarith only [(abs_le.mp (section_shift_mass hs σ i)).1], section_shifted_subset σ i⟩

end

end Window.Recover
