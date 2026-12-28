module

public import Joined.Recover.LogWidthWitness
public import Joined.Recover.SectionData

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Diffuse
open scoped symmDiff

namespace Window.Recover

theorem probability_symmDiff_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D E : Set Ω} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    μ.real (D ∆ E) = 2*μ.real (D \ E)+μ.real E-μ.real D := by
  rw [measureReal_symmDiff_eq hD hE]
  have hd := measureReal_sdiff_add_inter (μ := μ) (s := D) hE
  have he := measureReal_sdiff_add_inter (μ := μ) (s := E) hD
  rw [Set.inter_comm E D] at he
  linarith only [hd,he]

/-- A numerical threshold bracket on the coupling event gives a bound
on the symmetric difference with the central Gaussian half-line. -/
theorem coupled_threshold_bracket {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D Bad : Set Ω} {score : Ω → ℝ} {L z U : ℝ}
    (hL : L ≤ z) (hU : z ≤ U)
    (hLow : ∀ x ∉ Bad, score x ≤ L → x ∈ D)
    (hHigh : ∀ x ∉ Bad, x ∈ D → score x ≤ U) :
    μ.real (D ∆ {x | score x ≤ z}) ≤ μ.real Bad+μ.real {x | score x ∈ Set.Ioc L U} := by
  have hsub : D ∆ {x | score x ≤ z} ⊆ Bad ∪ {x | score x ∈ Set.Ioc L U} := by
    intro x hx
    by_cases hB : x ∈ Bad
    · exact Or.inl hB
    · apply Or.inr
      rcases hx with ⟨hD,hT⟩ | ⟨hT,hD⟩
      · exact ⟨hL.trans_lt (lt_of_not_ge hT),hHigh x hB hD⟩
      · exact ⟨lt_of_not_ge (fun hl => hD (hLow x hB hl)),hT.trans hU⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Closing the coupling after the choice of the monotone Gaussian section.
This form keeps the three contributions to the symmetric difference explicit. -/
theorem log_width_transfer_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D E T C Bad : Set Ω}
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    {d e t : ℝ} (hDE : D \ E ⊆ Bad) (hBad : μ.real Bad ≤ d)
    (hMass : μ.real E-μ.real D ≤ e)
    (hET : μ.real (E ∆ T) ≤ t) (hTC : μ.real (T ∆ C) ≤ d+e) :
    μ.real (D ∆ C) ≤ 3*d+2*e+t := by
  have hde := (measureReal_mono (μ := μ) hDE).trans hBad
  have h := measureReal_symmDiff_le (μ := μ) (s := D) (t := E) C
  have h' := measureReal_symmDiff_le (μ := μ) (s := E) (t := T) C
  rw [probability_symmDiff_mass μ hD hE] at h
  linarith only [hde,h,h',hMass,hET,hTC]

end Window.Recover
