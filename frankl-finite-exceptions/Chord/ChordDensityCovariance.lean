module

public import Chord.ChordCurvatureMomentComparison
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! The signed common-coordinate moments are covariances under
the probability measure tilted by the negative-half density. -/

open MeasureTheory Filter

namespace Chord

theorem densityTilt_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] {w : Ω → ℝ} (hw : ∀ᵐ t ∂μ, 0 < w t) (hInt : Integrable w μ) :
    IsProbabilityMeasure (μ.tilted fun t => Real.log (w t)) := by
  apply isProbabilityMeasure_tilted
  exact hInt.congr (hw.mono (fun _ ht => (Real.exp_log ht).symm))

theorem integrable_densityTilt_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w F : Ω → ℝ} (hw : ∀ᵐ t ∂μ, 0 < w t) (hI : Integrable w μ) :
    Integrable F (μ.tilted (fun t => Real.log (w t))) ↔ Integrable (fun t => w t*F t) μ := by
  have he : (fun t => Real.exp (Real.log (w t))) =ᵐ[μ] w := hw.mono (fun _ ht => Real.exp_log ht)
  have hExp := hI.congr he.symm
  rw [integrable_tilted_iff hExp]
  apply integrable_congr
  filter_upwards [he] with t ht
  change Real.exp (Real.log (w t))*F t = w t*F t
  rw [ht]

end Chord
