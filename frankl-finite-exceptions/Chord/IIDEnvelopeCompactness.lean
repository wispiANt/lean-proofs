module

public import Chord.ExtremalCompactness
public import Chord.IndependentUnitLaw

@[expose] public section

/-! The fixed-quota maximum is upper semicontinuous in the specified mean.
Its closed superlevel sets are continuous images of compact sets of laws. -/

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace Chord

theorem realLaw_mean_mem (ρ : ProbabilityMeasure I) :
    (∫ x, x ∂toRealLaw ρ) ∈ Icc (0 : ℝ) 1 :=
  (show UnitLaw (∫ x, x ∂toRealLaw ρ) from ⟨toRealLaw ρ,inferInstance,toRealLaw_support ρ,rfl⟩).mean_mem

noncomputable def realLawMean (ρ : ProbabilityMeasure I) : I :=
  ⟨∫ x, x ∂toRealLaw ρ,realLaw_mean_mem ρ⟩

theorem continuous_realLawMean : Continuous realLawMean :=
  (continuous_toRealLaw_integral id continuous_id).subtype_mk _

noncomputable def maximizingIIDValue (d : ℕ) (b : ℝ) (m : I) : ℝ :=
  sSup ((fun ρ : ProbabilityMeasure I => iidLowerTail d (toRealLaw ρ) b) ''
    {ρ | realLawMean ρ = m})

theorem exists_realLaw_at_maximizingIIDValue (d : ℕ) (b : ℝ) (m : I) :
    ∃ ρ : ProbabilityMeasure I, realLawMean ρ = m ∧
      iidLowerTail d (toRealLaw ρ) b = maximizingIIDValue d b m := by
  let K : Set (ProbabilityMeasure I) := {ρ | realLawMean ρ = m}
  let ρ₀ : ProbabilityMeasure I := ⟨Measure.dirac m,inferInstance⟩
  have hk : ρ₀ ∈ K := by
    apply Subtype.ext
    change ∫ x, x ∂toRealLaw ρ₀ = _
    simp [toRealLaw,ρ₀,Measure.map_dirac' measurable_subtype_coe]
  have hK : IsCompact K := (isClosed_eq continuous_realLawMean continuous_const).isCompact
  obtain ⟨ρ,hρ,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨ρ₀,hk⟩ hK
    ((upperSemicontinuous_iidTail d b).upperSemicontinuousOn K)
  refine ⟨ρ,hρ,?_⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨ρ,hρ,rfl⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact hmax hη

theorem upperSemicontinuous_maximizingIIDValue (d : ℕ) (b : ℝ) :
    UpperSemicontinuous (maximizingIIDValue d b) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro s
  let K := {ρ : ProbabilityMeasure I | s ≤ iidLowerTail d (toRealLaw ρ) b}
  have hK : IsCompact K :=
    ((upperSemicontinuous_iidTail d b).isClosed_preimage s).isCompact
  have he : maximizingIIDValue d b ⁻¹' Ici s = realLawMean '' K := by
    ext m
    constructor
    · intro hm
      obtain ⟨ρ,hρ,hp⟩ := exists_realLaw_at_maximizingIIDValue d b m
      exact ⟨ρ,show s ≤ iidLowerTail d (toRealLaw ρ) b from hp.symm ▸ hm,hρ⟩
    · rintro ⟨ρ,hρ,h⟩
      have hbounded : BddAbove ((fun ρ : ProbabilityMeasure I => iidLowerTail d (toRealLaw ρ) b) ''
          {η | realLawMean η = m}) := by
        refine ⟨1,?_⟩
        rintro _ ⟨η,_,rfl⟩
        exact measureReal_le_one
      exact hρ.trans (le_csSup hbounded ⟨ρ,h,rfl⟩)
  rw [he]
  exact (hK.image continuous_realLawMean).isClosed

theorem iidLowerTail_le_maximizingIIDValue {d : ℕ} {b : ℝ} {m : I}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    (hm : (∫ y, y ∂μ) = m) : iidLowerTail d μ b ≤ maximizingIIDValue d b m := by
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hc : Measurable clamp := continuous_projIcc.measurable
  let ρ : ProbabilityMeasure I := ⟨μ.map clamp,⟨by
    rw [Measure.map_apply hc MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩⟩
  have hρ : toRealLaw ρ = μ := by
    rw [toRealLaw, show (ρ : Measure I) = μ.map clamp from rfl,
      Measure.map_map measurable_subtype_coe hc]
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hμ] with y hy
        change (clamp y : ℝ) = y
        simp [clamp, Set.projIcc_of_mem _ hy]
      _ = μ := Measure.map_id
  have hb : BddAbove ((fun ρ : ProbabilityMeasure I => iidLowerTail d (toRealLaw ρ) b) ''
      {ρ | realLawMean ρ = m}) := by
    refine ⟨1,?_⟩
    rintro _ ⟨η,_,rfl⟩
    exact measureReal_le_one
  rw [← hρ]
  apply le_csSup hb
  refine ⟨ρ,?_,rfl⟩
  apply Subtype.ext
  change (∫ y, y ∂toRealLaw ρ) = _
  rwa [hρ]

theorem maximizingIIDValue_mem {d : ℕ} {b : ℝ} {m : I} :
    maximizingIIDValue d b m ∈ Icc 0 1 := by
  obtain ⟨ρ,_,he⟩ := exists_realLaw_at_maximizingIIDValue d b m
  rw [← he]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

end Chord
