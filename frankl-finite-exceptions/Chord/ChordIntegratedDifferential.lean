module

public import Chord.ChordCurveMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Evaluate the integrated differential in an arbitrary parameter direction. -/

open MeasureTheory Set Filter

namespace Chord.AnalyticKernel

theorem integrableOn_curveDifferential {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) :
    IntegrableOn (fun a => curveDifferential d p (σ*a)) (Ioi 0) := by
  have hV : 0 < p.2.2 := hp.2.2
  have h₀ := integrableOn_curveWeight_power hd hp hσ 0
  have h₁ := integrableOn_curveWeight_power hd hp hσ 1
  let C := (d : ℝ)+3
  let B := ((d : ℝ)+1)/p.2.2
  have hI : IntegrableOn (fun a => C*(a*curveWeight d p.1 p.2.1 p.2.2 (σ*a))+
      B*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0) := by
    simp only [pow_zero,one_mul] at h₀
    simp only [pow_one] at h₁
    exact (h₁.const_mul C).add (h₀.const_mul B)
  have hC (M D W : ℝ) : Continuous (fun a => curveSlope d p.1 p.2.1 p.2.2 M D W (σ*a)) :=
    (continuous_curveSlope_arg d p.1 p.2.1 M D W hV.le).comp (continuous_const.mul continuous_id)
  have hCD : Continuous (fun a => curveDifferential d p (σ*a)) := by
    unfold curveDifferential
    fun_prop
  apply hI.mono' hCD.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
  have h := norm_curveDifferential_le hd p (σ*a) hV
  rw [abs_mul,hσ,one_mul,abs_of_nonneg (mem_Ioi.mp ha).le] at h
  exact h.trans_eq (by dsimp [B,C]; ring)

theorem halfIntegralDifferential_apply {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) (v : CurveParameters) :
    halfIntegralDifferential d σ p v =
      ∫ a in Ioi 0, curveSlope d p.1 p.2.1 p.2.2 v.1 v.2.1 v.2.2 (σ*a) := by
  unfold halfIntegralDifferential
  rw [ContinuousLinearMap.integral_apply (integrableOn_curveDifferential hd hp hσ) v]
  simp only [curveDifferential_apply]

end Chord.AnalyticKernel
