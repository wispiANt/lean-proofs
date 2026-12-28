module

public import Chord.ChordDifferentiableMoments
public import Chord.ChordLevelVarianceSlope

@[expose] public section

/-! Differentiability of the variance derivative, from the signed
first moments and the positive denominator in its exact formula. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem differentiableAt_curveSignedIntegral_identity {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (L : ℝ) :
    DifferentiableAt ℝ (fun q : CurveParameters => curveSignedIntegral d q L id) p := by
  have hP := (weightedHalfIntegral_power_differentiable hd hp (σ := 1) (by norm_num) 1)
    |>.differentiableAt
  have hN := (weightedHalfIntegral_power_differentiable hd hp (σ := -1) (by norm_num) 1)
    |>.differentiableAt
  have h := hP.add (hN.const_mul L)
  have he (q : CurveParameters) :
      curveSignedIntegral d q L id =
        curveWeightedHalfIntegral d 1 (fun a => a^1) q+
          L*curveWeightedHalfIntegral d (-1) (fun a => a^1) q := by
    unfold curveSignedIntegral curveWeightedHalfIntegral
    simp only [one_mul,neg_one_mul,pow_one,id_eq,mul_comm (curveWeight d q.1 q.2.1 q.2.2 _),
      neg_mul,integral_neg,mul_neg,sub_neg_eq_add]
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun q => he q))

theorem differentiableAt_curveSignedIntegral_tau {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (L : ℝ) :
    DifferentiableAt ℝ (fun q : CurveParameters =>
      curveSignedIntegral d q L (curveTau d q.1 q.2.2)) p := by
  have hP := differentiableAt_halfIntegral_tau hd hp (σ := 1) (by norm_num)
  have hN := differentiableAt_halfIntegral_tau hd hp (σ := -1) (by norm_num)
  have h := hP.sub (hN.const_mul L)
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall (fun q => by
    simp only [curveSignedIntegral,Pi.sub_apply,one_mul,neg_one_mul,
      mul_comm (curveTau d _ _ _)])

theorem differentiableAt_finiteChordLevel_varianceSlope {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    DifferentiableAt ℝ (fun v : ℝ => levelDifferential d L m v (0,1)) V := by
  let G (v : ℝ) := chordLevelDeficit d m (v/(d : ℝ)) L
  let F (v : ℝ) : CurveParameters := (m,G v,v)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : F V ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have h₀ := (hasStrictFDerivAt_finiteChordLevel hd hm hV hL).hasFDerivAt.differentiableAt
  have hG : DifferentiableAt ℝ G V := by
    exact h₀.comp V (show DifferentiableAt ℝ (fun v : ℝ => (m,v)) V from by fun_prop)
  have hF : DifferentiableAt ℝ F V := by unfold F; fun_prop
  have hI := (differentiableAt_curveSignedIntegral_identity hd hp L).comp V hF
  have hT := (differentiableAt_curveSignedIntegral_tau hd hp L).comp V hF
  have hpos := curveSignedIntegral_identity_pos hd hp hL.le
  have h := (hT.const_mul (-(1+1/(d : ℝ)))).div hI hpos.ne'
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hV] with v hv'
  exact finiteChordLevel_varianceDerivative_eq hd hm hv' hL

end Chord.AnalyticKernel
