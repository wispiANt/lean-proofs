module

public import Chord.ChordDifferentiableMoments
public import Chord.ChordLevelVarianceSlope

@[expose] public section

/-! Derivative of the signed first argument moment along the
fixed-mean variance path. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem hasDerivAt_halfIntegral_argument_variancePath {d : ℕ} (hd : 0 < d) {m V D σ : ℝ}
    {G : ℝ → ℝ} (hp : (m,G V,V) ∈ curveParameterDomain d) (hσ : |σ| = 1)
    (hG : HasDerivAt G D V) :
    HasDerivAt (fun t => ∫ a in Ioi 0, (σ*a)*curveWeight d m (G t) t (σ*a))
      (∫ a in Ioi 0, (σ*a)*curveSlope d m (G V) V 0 D 1 (σ*a)) V := by
  let P (t : ℝ) : CurveParameters := (m,G t,t)
  have hP : HasDerivAt P (0,D,1) V :=
    (hasDerivAt_const V m).prodMk (hG.prodMk (hasDerivAt_id V))
  have h := (weightedHalfIntegral_power_differentiable hd hp hσ 1).comp_hasDerivAt V hP
  have hI := integrableOn_curveWeight_power hd hp hσ 1
  have h₂ := integrableOn_curveWeight_power hd hp hσ 2
  let C := (d : ℝ)+3
  let B := ((d : ℝ)+1)/V
  let W (a : ℝ) := curveWeight d m (G V) V (σ*a)
  have hV : 0 < V := hp.2.2
  have hD : IntegrableOn (fun a => C*(a^2*W a)+B*(a*W a)) (Ioi 0) := by
    simp only [pow_one] at hI
    exact (h₂.const_mul C).add (hI.const_mul B)
  have hDI : IntegrableOn (fun a => a • curveDifferential d (P V) (σ*a)) (Ioi 0) := by
    apply hD.mono'
    · have hC (M D W : ℝ) : Continuous (fun a => curveSlope d m (G V) V M D W (σ*a)) :=
        (continuous_curveSlope_arg d m (G V) M D W hV.le).comp (continuous_const.mul continuous_id)
      have hCD : Continuous (fun a => curveDifferential d (P V) (σ*a)) := by
        unfold curveDifferential P
        fun_prop
      exact (continuous_id.smul hCD).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with a ha
      have hN := norm_curveDifferential_le hd (P V) (σ*a) hV
      rw [abs_mul,hσ,one_mul,abs_of_nonneg ha.le] at hN
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_left hN ha.le).trans_eq (by dsimp [P,B,C,W]; ring)
  have h' := h.const_mul σ
  rw [weightedHalfIntegralDifferential,
    ContinuousLinearMap.integral_apply (by simpa only [pow_one,IntegrableOn,P] using hDI) (0,D,1)] at h'
  simp only [pow_one] at h'
  have he (t : ℝ) : σ*curveWeightedHalfIntegral d σ (fun a => a^1) (P t) =
      ∫ a in Ioi 0, (σ*a)*curveWeight d m (G t) t (σ*a) := by
    unfold curveWeightedHalfIntegral P
    rw [← integral_const_mul]
    simp only [pow_one,mul_assoc]
  have he' : σ*(∫ a in Ioi 0, (a • curveDifferential d (P V) (σ*a)) (0,D,1)) =
      ∫ a in Ioi 0, (σ*a)*curveSlope d m (G V) V 0 D 1 (σ*a) := by
    rw [← integral_const_mul]
    simp only [_root_.smul_apply,smul_eq_mul,curveDifferential_apply,P,mul_assoc]
  rw [he'] at h'
  exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by simpa only [Function.comp_apply,pow_one] using (he t).symm))

end Chord.AnalyticKernel
