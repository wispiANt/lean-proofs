module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Joined.Recover.SectionInputs

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Diffuse
open scoped ENNReal Pointwise

namespace Window.Recover

/-- The unshifted carrier is a finite union of closed prefix regions. -/
theorem section_carrier₀_closed {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : IsClosed (σ.carrier₀ i τ) := by
  let D := (s.family i).filter fun X =>
    τ.isSome ∧ rowEndType (s.params i).r (σ.B i) X = τ
  have he : σ.carrier₀ i τ = ⋃ X ∈ (D : Set (Row (s.params i).n)),
      ⋂ j : ℕ, ⋂ _ : j ≤ σ.middle i, {g : Vec (σ.middle i) |
        σ.noiseScale i*inner ℝ (prefixVec (σ.middle i) j) g-σ.e i j ≤
          (σ.midCount i j X : ℝ)-σ.midRate i τ*j} := by
    ext g
    simp only [SectionSpec.carrier₀,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,mem_coe,mem_filter,D]
    tauto
  rw [he]
  apply D.finite_toSet.isClosed_biUnion
  intro X _
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

/-- All priced carriers are closed, including the empty dummy type. -/
theorem section_carrier_closed (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (τ : EndType (σ.B i)) : IsClosed (σ.carrier i τ) := by
  have h₀ := section_carrier₀_closed σ i τ
  have hB : IsCompact (σ.edgeBall i) := by
    unfold SectionSpec.edgeBall
    rw [Set.inter_comm]
    exact (isCompact_closedBall 0 1).inter_right (Submodule.isClosed_of_finiteDimensional _)
  have h : σ.carrier i τ =
      (fun g : Vec (σ.middle i) => g+σ.translation i) ⁻¹' (σ.carrier₀ i τ) + σ.edgeBall i := by
    ext g
    simp only [SectionSpec.carrier,Set.mem_ofPred_eq,Set.mem_add,Set.mem_preimage]
    exact ⟨by rintro ⟨x,hx,b,hb,rfl⟩; exact ⟨x-σ.translation i,by simpa using hx,b,hb,rfl⟩,
      by rintro ⟨x,hx,b,hb,rfl⟩; exact ⟨x+σ.translation i,hx,b,hb,by simp⟩⟩
  rw [h]
  exact (h₀.preimage (by fun_prop)).add_right_of_isCompact hB

theorem isProbabilityMeasure_sliceMeasure (a : Parameters) (ha : a.Valid) :
    IsProbabilityMeasure (sliceMeasure a) := by
  have h : (Window.slice a.n a.d).card ≠ 0 := by
    rw [Window.slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_pos ((Nat.le_add_left _ _).trans ha.2.2)).ne'
  refine ⟨?_⟩
  simp only [sliceMeasure,Measure.uniformOfFinset_apply,Set.mem_univ,filter_true]
  exact ENNReal.div_self (by exact_mod_cast h) (ENNReal.natCast_ne_top _)

theorem isProbabilityMeasure_endTypeLaw (a : Parameters) (ha : a.Valid) (B : ℕ) :
    IsProbabilityMeasure (endTypeLaw a B) := by
  letI := isProbabilityMeasure_sliceMeasure a ha
  unfold endTypeLaw
  infer_instance

end Window.Recover
