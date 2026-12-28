module

public import Chord.FiniteVariation
public import Chord.IndependentUnitLaw

@[expose] public section

/-! Move between the independent random variables in the lower-tail bound
and the iid product of their common law. -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

theorem iid_commonLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (j : Fin d) (Y : Fin d → Ω → ℝ)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i, P.map (Y i) = P.map (Y j)) {m : ℝ}
    (hrange : ∀ᵐ ω ∂P, Y j ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∫ ω, Y j ω ∂P = m) :
    let ρ := P.map (Y j)
    ∃ _ : IsProbabilityMeasure ρ,
      (∀ᵐ z ∂ρ, z ∈ Icc (0 : ℝ) 1) ∧ (∫ z, z ∂ρ) = m ∧
      (∀ b, P.real {ω | ∑ i, Y i ω ≤ b} = iidLowerTail d ρ b) ∧
      ((∀ᵐ z ∂ρ, z ∈ ({0,1} : Set ℝ)) ↔ ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) := by
  intro ρ
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hmeas j).aemeasurable).mpr inferInstance
  refine ⟨inferInstance,(ae_map_iff (hmeas j).aemeasurable measurableSet_Icc).mpr hrange,?_,?_,?_⟩
  · change (∫ z, id z ∂P.map (Y j)) = m
    rw [integral_map (hmeas j).aemeasurable aestronglyMeasurable_id]
    exact hmean
  · intro b
    have hsm : Measurable (fun ω : Ω => ∑ i, Y i ω) := Finset.measurable_sum _ (fun i _ => hmeas i)
    have hVec : Measurable (fun ω : Ω => (Y · ω)) := measurable_pi_iff.mpr hmeas
    have hmap : P.map (fun ω : Ω => ∑ i, Y i ω) = iidSumLaw d ρ := by
      change P.map ((fun ω : Fin d → ℝ => ∑ i, ω i) ∘ (fun ω : Ω => (Y · ω))) =
        iidSumLaw d ρ
      rw [iidSumLaw, ← Measure.map_map (measurable_iidSum d) hVec,
        hind.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)]
      rw [show (fun i : Fin d => P.map (Y i)) = (fun _ : Fin d => ρ) from funext hlaw]
    change _ = (iidSumLaw d ρ).real (Iic b)
    rw [← hmap, map_measureReal_apply hsm measurableSet_Iic]
    rfl
  · constructor
    · intro he i
      exact (ae_map_iff (hmeas i).aemeasurable ((measurableSet_singleton 1).insert 0)).mp
        (show ∀ᵐ z ∂P.map (Y i), z ∈ ({0,1} : Set ℝ) by rwa [hlaw i])
    · intro h
      exact (ae_map_iff (hmeas j).aemeasurable ((measurableSet_singleton 1).insert 0)).mpr (h j)

end Chord
