module

public import Joined.BridgeExactCoupling

@[expose] public section

/-! Converting the exact row marginal into the finite normalization
used by the window statements. -/

open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

theorem uniform_slice_finset_mass {M k : ℕ} (μ : Measure (Finset (Fin M))) [IsFiniteMeasure μ]
    (hμ : IsUniformSlice (k := k) μ) (F : Finset (Finset (Fin M))) (hF : F ⊆ slice M k) :
    μ.real (F : Set (Finset (Fin M))) = (F.card : ℝ)/(M.choose k : ℝ) := by
  classical
  have hμsingle (X : Finset (Fin M)) (hX : X ∈ slice M k) :
      μ.real {X} = 1/(M.choose k : ℝ) := by
    rw [measureReal_def,hμ.2 X hX,ENNReal.toReal_ofReal (by positivity)]
  induction F using Finset.induction_on with
  | empty => simp
  | insert X F hX ih =>
    have hsub : F ⊆ slice M k := fun Y hY => hF (Finset.mem_insert_of_mem hY)
    have hm : X ∈ slice M k := hF (mem_insert_self _ _)
    have he : (↑(insert X F) : Set (Finset (Fin M))) = {X} ∪ (F : Set (Finset (Fin M))) := by
      ext y
      simp
    rw [he,measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using hX))
      F.finite_toSet.measurableSet,hμsingle X hm,ih hsub,card_insert_of_notMem hX,Nat.cast_add]
    push_cast
    ring

theorem uniform_slice_event_mass {M k : ℕ} (μ : Measure (Finset (Fin M))) [IsProbabilityMeasure μ]
    (hμ : IsUniformSlice (k := k) μ) (A : Set (Finset (Fin M))) [DecidablePred (· ∈ A)] :
    μ.real A = ((slice M k).filter (· ∈ A)).card/(M.choose k : ℝ) := by
  classical
  have hS : MeasurableSet (↑(slice M k) : Set (Finset (Fin M))) := (slice M k).finite_toSet.measurableSet
  have hnull : μ (↑(slice M k) : Set (Finset (Fin M)))ᶜ = 0 := by
    rw [measure_compl hS (measure_ne_top _ _),hμ.1,measure_univ,tsub_self]
  have he : μ.real A = μ.real (A ∩ ↑(slice M k)) := by
    have hae : A =ᵐ[μ] A ∩ ↑(slice M k) := by
      filter_upwards [mem_ae_iff.mpr hnull] with x hx
      simp [hx]
    exact congrArg ENNReal.toReal (measure_congr hae)
  rw [he,← show (↑((slice M k).filter (· ∈ A)) : Set (Finset (Fin M))) =
      A ∩ ↑(slice M k) by ext x; simp [and_comm]]
  exact uniform_slice_finset_mass μ hμ _ (filter_subset _ _)

/-- Any joint law with the exact uniform-slice and Gaussian marginals
is a probability measure. -/
theorem bridge_joint_probability {M : ℕ} (μ : Measure (Finset (Fin M) × Vec M))
    (hμ : μ.map Prod.snd = stdGaussian (Vec M)) : IsProbabilityMeasure μ :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp (hμ ▸ inferInstance)

end Diffuse
