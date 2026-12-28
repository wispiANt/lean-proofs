module

public import Joined.Recover.LogWidthFinish
public import Joined.Recover.LogWidthTransfer

@[expose] public section

open MeasureTheory
open scoped symmDiff

namespace Window.Recover

/-- The final mass bookkeeping of §9 after the Gaussian rounding estimate.
All masses can be taken on the original coupling space. -/
theorem log_width_combine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {D C E E' T Bad : Set Ω}
    (hD : MeasurableSet D) (hCmeas : MeasurableSet C) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hEE' : E ⊆ E') (hDom : μ.real C ≤ μ.real D)
    {b f k : ℝ} (hk : 0 ≤ k)
    (hBad : μ.real Bad ≤ b) (hDE : D \ E ⊆ Bad)
    (hC : μ.real (T ∆ C) ≤ b+f)
    (hUpper : μ.real E' ≤ μ.real T+f)
    (hRound : μ.real (E ∆ T) ≤ k*(μ.real E'-μ.real E)+|μ.real E-μ.real T|) :
    μ.real (D ∆ C) ≤ (2*k+6)*b+(2*k+4)*f := by
  have hde := (measureReal_mono (μ := μ) hDE).trans hBad
  have hCD : |μ.real T-μ.real C| ≤ b+f :=
    (abs_measureReal_sub_le_measureReal_symmDiff hT.nullMeasurableSet hCmeas.nullMeasurableSet).trans hC
  have hELower : μ.real T-(2*b+f) ≤ μ.real E := by
    have he := measureReal_sdiff_add_inter (μ := μ) (s := D) hE
    have hInt : μ.real (D ∩ E) ≤ μ.real E := measureReal_mono Set.inter_subset_right
    have h := (abs_le.mp hCD).2
    linarith only [he,hInt,hde,hDom,h]
  have hEUpper : μ.real E ≤ μ.real T+f := (measureReal_mono hEE').trans hUpper
  have hGrow : μ.real E'-μ.real E ≤ 2*b+2*f := by linarith only [hUpper,hELower]
  have hEDev : |μ.real E-μ.real T| ≤ 2*b+f := by
    have hb : 0 ≤ b := measureReal_nonneg.trans hBad
    exact abs_le.mpr ⟨by linarith only [hELower],by linarith only [hEUpper,hb]⟩
  have hED : μ.real E-μ.real D ≤ b+2*f := by
    have h := (abs_le.mp hCD).2
    linarith only [hEUpper,hDom,h]
  have hDErr : μ.real (D ∆ E) ≤ 3*b+2*f := by
    rw [probability_symmDiff_mass μ hD hE]
    linarith only [hde,hED]
  have h₁ := measureReal_symmDiff_le (μ := μ) (s := D) (t := E) C
  have h₂ := measureReal_symmDiff_le (μ := μ) (s := E) (t := T) C
  have h₃ := mul_le_mul_of_nonneg_left hGrow hk
  linarith only [h₁,h₂,h₃,hRound,hDErr,hEDev,hC]

end Window.Recover
