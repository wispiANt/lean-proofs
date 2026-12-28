module

public import Chord.ChordNegativeMomentGrowth

public import Chord.ChordCurveAverage

@[expose] public section

/-! Normalize the negative-half density, with exact transfer of
weighted integrals and polynomially bounded moments. -/

open Set MeasureTheory Filter
open scoped ENNReal

namespace Chord.AnalyticKernel

noncomputable def negativeMomentMeasure (d : ℕ) (p : CurveParameters) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).tilted (fun a => Real.log (curveWeight d p.1 p.2.1 p.2.2 (-a)))

theorem negativeMomentMeasure_ae_pos (d : ℕ) (p : CurveParameters) :
    ∀ᵐ a ∂negativeMomentMeasure d p, a ∈ Ioi (0 : ℝ) :=
  (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem negativeMomentMeasure_pos_mass {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) :
    0 < ∫ a in Ioi (0 : ℝ), curveWeight d p.1 p.2.1 p.2.2 (-a) := by
  have h := (NegativeMomentGrowth.constant 1).integrableOn_weight hd hp
  simp only [mul_one] at h
  exact integral_Ioi_pos_of_fn_pos h (fun a _ => curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le)

theorem negativeMomentMeasure_probability {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) : IsProbabilityMeasure (negativeMomentMeasure d p) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hμ : μ Set.univ = ∞ := by simp [μ,Measure.restrict_apply,Real.volume_Ioi]
  letI : NeZero μ :=
    ⟨fun h => by simpa [h] using hμ⟩
  apply densityTilt_isProbabilityMeasure (μ := μ)
  · exact Eventually.of_forall fun a => curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le
  · change IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (-a)) (Ioi 0)
    simpa only [mul_one] using (NegativeMomentGrowth.constant 1).integrableOn_weight hd hp

theorem negativeMomentMeasure_integral {d : ℕ} {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (F : ℝ → ℝ) :
    ∫ a, F a ∂negativeMomentMeasure d p =
      (∫ a in Ioi (0 : ℝ), curveWeight d p.1 p.2.1 p.2.2 (-a)*F a)/
        (∫ a in Ioi (0 : ℝ), curveWeight d p.1 p.2.1 p.2.2 (-a)) := by
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  have he (a : ℝ) : Real.exp (Real.log (T a)) = T a :=
    Real.exp_log (curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le)
  unfold negativeMomentMeasure
  change ∫ a, F a ∂(volume.restrict (Ioi (0 : ℝ))).tilted (fun a => Real.log (T a)) = _
  rw [integral_tilted]
  simp_rw [he,smul_eq_mul,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  ring

theorem NegativeMomentGrowth.integrable_negativeMomentMeasure {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) {F : ℝ → ℝ}
    (hF : NegativeMomentGrowth F) : Integrable F (negativeMomentMeasure d p) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  have hT : Integrable T μ := by
    change IntegrableOn T (Ioi 0)
    simpa only [T,mul_one] using (NegativeMomentGrowth.constant 1).integrableOn_weight hd hp
  exact (integrable_densityTilt_iff (μ := μ)
    (Eventually.of_forall fun a => curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le) hT).mpr
    (hF.integrableOn_weight hd hp)

end Chord.AnalyticKernel
