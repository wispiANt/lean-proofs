module

public import Chord.ChordCurveIntegralDerivative
public import Chord.LowerEOriginIdentify

@[expose] public section

/-! The positive averaging measure in the level-curve formulas, and the
strict upper bound on the mean slope in equation (8). -/

open MeasureTheory Set Filter

namespace Chord.AnalyticKernel

theorem integral_Ioi_pos_of_fn_pos {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t) : 0 < ∫ t in Ioi 0, F t := by
  have hposAE := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hpos
  have hnon := hposAE.mono (fun _ h => h.le)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnon)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnon hF).mp he.symm
  have he₀ := (hz.and hposAE).mono (fun _ ht => ht.2.ne' ht.1)
  have hs : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
    intro h
    have h₁ := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [Measure.restrict_apply] at h₁
  exact hs (by simpa only [eventually_false_iff_eq_bot, ae_eq_bot] using he₀)

end Chord.AnalyticKernel
