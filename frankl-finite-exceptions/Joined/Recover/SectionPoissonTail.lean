module

public import Joined.Recover.EndPoissonAtoms
public import Joined.Recover.GridScoreLaw
public import Joined.Recover.SectionMass

@[expose] public section

open Set Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal

namespace Window.Recover

theorem section_dummy_empty (s : Sequence) (σ : SectionSpec s) (i : ℕ) :
    σ.carrier i none = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro g ⟨x,hx,_,_,_⟩
  exact (by simpa only [SectionSpec.carrier₀,Set.mem_ofPred_eq,Option.isSome_none,
    Bool.false_eq_true,false_and] using hx)

theorem section_encode_score {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (b : EndCell (σ.B i) → ℝ) (z : EndCell (σ.B i) → ℕ)
    (q : EndCell (σ.B i) → Fin (4*(σ.B i)+1)) (hq : encodeEndCounts z = some q) :
    σ.endScore i b (some q) = gridCountScore (endCellRate (s.params i).r (σ.B i)) b z := by
  have hz := (encodeEndCounts_some z q).mp hq
  simp only [SectionSpec.endScore,Option.elim_some,gridCountScore,endCellRate,hz.2]
  rfl

set_option maxHeartbeats 1000000 in
/-- Transfer an encoded type event to the independent Poisson–Gaussian
model, using inclusion after encoding. -/
theorem section_poisson_event (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (b : EndCell (σ.B i) → ℝ) (v : Vec (σ.middle i)) (A : Set ℝ)
    (E : EndType (σ.B i) → Set (Vec (σ.middle i))) (hA : MeasurableSet A)
    (hE : ∀ τ, MeasurableSet (E τ))
    (hLift : ∀ z g, g ∈ E (encodeEndCounts z) →
      gridCountScore (endCellRate (s.params i).r (σ.B i)) b z+inner ℝ v g ∈ A) :
    σ.mass i E ≤
      (poissonGaussianTest (endCellRate (s.params i).r (σ.B i)) b (gaussianScoreVariance v) :
        Measure ℝ).real A +
      ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ}-
        (endPoissonLaw (s.params i).r (σ.B i)).real {τ}| := by
  let B := σ.B i
  let r := (s.params i).r
  let μ := independentCounts r B
  let γ := stdGaussian (Vec (σ.middle i))
  let F (x : (EndCell B → ℕ) × Vec (σ.middle i)) := (encodeEndCounts x.1,x.2)
  let S (x : (EndCell B → ℕ) × Vec (σ.middle i)) :=
    gridCountScore (endCellRate r B) b x.1+inner ℝ v x.2
  have hF : Measurable F := Measurable.of_discrete.prodMap measurable_id
  have hNat : Measurable (gridCountScore (endCellRate r B) b) := Measurable.of_discrete
  have hG : Measurable (fun g : Vec (σ.middle i) => inner ℝ v g) := by fun_prop
  have hS : Measurable S := (hNat.comp measurable_fst).add (hG.comp measurable_snd)
  have hMap : (μ.prod γ).map F = (endPoissonLaw r B).prod γ := by
    rw [endPoissonLaw_eq]
    change (μ.prod γ).map (Prod.map encodeEndCounts id) = (μ.map encodeEndCounts).prod γ
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,Measure.map_id]
  have hTail := section_mass_change_type σ i (endPoissonLaw r B) E
  refine hTail.trans (add_le_add_left ?_ _)
  haveI := isProbabilityMeasure_endPoissonLaw r B
  rw [← typedEvent_prod_mass _ _ hE,← hMap]
  have hPre : ((μ.prod γ).map F).real (typedEvent E) = (μ.prod γ).real (F ⁻¹' typedEvent E) := by
    simp only [Measure.real,Measure.map_apply hF (typedEvent_measurable hE)]
  rw [hPre]
  have hSub : F ⁻¹' typedEvent E ⊆ S ⁻¹' A := by
    intro x hx
    exact hLift x.1 x.2 hx
  have hLaw := grid_vector_score_law (endCellRate r B) b v
  change (μ.prod γ).map S = _ at hLaw
  rw [← hLaw]
  change ((μ.prod γ) (F ⁻¹' typedEvent E)).toReal ≤ (((μ.prod γ).map S) A).toReal
  rw [Measure.map_apply hS hA]
  exact measureReal_mono hSub

/-- Replace the finite end-type law by independent Poisson counts and
drop the carrier restriction in the low-score part. -/
theorem section_poisson_low_tail (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (b : EndCell (σ.B i) → ℝ) (v : Vec (σ.middle i)) (t : ℝ) :
    σ.mass i (fun τ => σ.carrier i τ ∩ {g | σ.endScore i b τ+inner ℝ v g ≤ t}) ≤
      (poissonGaussianTest (endCellRate (s.params i).r (σ.B i)) b (gaussianScoreVariance v) :
        Measure ℝ).real (Iic t) +
      ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ}-
        (endPoissonLaw (s.params i).r (σ.B i)).real {τ}| := by
  apply section_poisson_event s σ i b v (Iic t) _ measurableSet_Iic
  · intro τ
    exact (section_carrier_closed s σ i τ).measurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
  · intro z g hg
    have hType : encodeEndCounts z ≠ none := by
      intro h
      have hg' := hg.1
      rw [h,section_dummy_empty] at hg'
      exact hg'
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hType
    have ht := hg.2
    change σ.endScore i b (encodeEndCounts z)+inner ℝ v g ≤ t at ht
    rw [hq,section_encode_score σ i b z q hq] at ht
    exact ht

end Window.Recover
