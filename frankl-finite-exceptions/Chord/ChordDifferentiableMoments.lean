module

public import Chord.ChordCurveMoments
public import Chord.ChordCurveTauIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! Differentiability of the first moments used to differentiate
the variance derivative of the level a second time. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem weightedHalfIntegral_power_differentiable {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) (k : ℕ) :
    HasFDerivAt (curveWeightedHalfIntegral d σ (fun a => a^k))
      (weightedHalfIntegralDifferential d σ (fun a => a^k) p) p := by
  have hm := hp.1
  have hδ := hp.2.1
  have hV := hp.2.2
  let θ := min (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)/4
  have hpos : 0 < p.2.1+(d : ℝ)*(1-p.1) := by linarith only [hδ.1]
  have hneg : 0 < 1+(d : ℝ)*p.1-p.2.1 := sub_pos.mpr hδ.2
  have hθ : 0 < θ := div_pos (lt_min hpos hneg) (by norm_num)
  have hv : 0 < p.2.2/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  apply (weightedHalfIntegral_differential_and_continuity hd p (w := fun a => a^k)
    (by fun_prop) hσ hV hθ ?_).1
  have hI : IntegrableOn (fun a => Real.exp (3*θ*a)*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0) := by
    have hs := abs_eq_abs.mp (show |σ| = |(1 : ℝ)| by simpa only [abs_one] using hσ)
    rcases hs with rfl | rfl
    · simp only [one_mul]
      apply integrableOn_curveWeight_pos_exponential_moment hm.2 hv
      have he := min_le_left (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
      dsimp [θ]
      linarith only [hpos,he]
    · simp only [neg_one_mul]
      apply integrableOn_curveWeight_neg_exponential_moment hm.1 hv
      have he := min_le_right (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
      dsimp [θ]
      linarith only [hneg,he]
  let C : ℝ := (k.factorial : ℝ)/θ^k
  apply (hI.const_mul C).mono'
  · have hT := (continuous_curveWeight_arg d p.1 p.2.1 hV.le).comp
      (continuous_const.mul continuous_id : Continuous (fun a : ℝ => σ*a))
    exact (by fun_prop : Continuous (fun a : ℝ => |a^k| *(Real.exp (2*θ*a)*
      curveWeight d p.1 p.2.1 p.2.2 (σ*a)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have ha' := (mem_Ioi.mp ha).le
    have hT := (curveWeight_pos d p.1 p.2.1 (σ*a) hV.le).le
    have h := Real.pow_div_factorial_le_exp (θ*a) (mul_nonneg hθ.le ha') k
    have hh : a^k ≤ C*Real.exp (θ*a) := by
      have hK : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [mul_pow,div_le_iff₀ hK] at h
      dsimp [C]
      rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hθ _)]
      simpa only [mul_comm (θ^k) (a^k),mul_comm (Real.exp (θ*a)) (k.factorial : ℝ)] using h
    rw [Real.norm_of_nonneg (by positivity),abs_of_nonneg (pow_nonneg ha' _)]
    refine (mul_le_mul_of_nonneg_right hh (mul_nonneg (Real.exp_pos _).le hT)).trans_eq ?_
    rw [show 3*θ*a = θ*a+2*θ*a by ring,Real.exp_add]
    ring

theorem differentiableAt_halfIntegral_tau {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) :
    DifferentiableAt ℝ
      (fun v : CurveParameters => ∫ a in Ioi 0,
        curveTau d v.1 v.2.2 (σ*a)*curveWeight d v.1 v.2.1 v.2.2 (σ*a)) p := by
  let C : ℝ := ((d+1 : ℕ) : ℝ)/(d : ℝ)
  let F (q : CurveParameters) : CurveParameters := (q.1,q.2.1,q.2.2*C)
  have hC : 0 < C := by unfold C; positivity
  have hdom (q : CurveParameters) (hq : q ∈ curveParameterDomain d) :
      F q ∈ curveParameterDomain (d+1) := by
    have hm := hq.1
    have hδ := hq.2.1
    have hV := hq.2.2
    refine ⟨hm,⟨?_,?_⟩,mul_pos hV hC⟩
    · change -((d+1 : ℕ) : ℝ)*(1-q.1) < q.2.1
      have hm' := sub_pos.mpr hm.2
      push_cast
      linarith only [hδ.1,hm']
    · change q.2.1 < 1+((d+1 : ℕ) : ℝ)*q.1
      have hm' := hm.1
      push_cast
      linarith only [hδ.2,hm']
  have hF : DifferentiableAt ℝ F p := by unfold F; fun_prop
  have hI₀ := (halfIntegral_differential_on_domain hd p hp hσ).1.differentiableAt
  have hI₁' := (halfIntegral_differential_on_domain (show 0 < d+1 by omega) (F p) (hdom p hp) hσ).1
  have hI₁ := hI₁'.differentiableAt.comp p hF
  have hV₀ : DifferentiableAt ℝ (fun q : CurveParameters => q.2.2) p := by fun_prop
  have hV : DifferentiableAt ℝ (fun q : CurveParameters => (d : ℝ)/q.2.2) p := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using (hV₀.inv hp.2.2.ne').const_mul (d : ℝ)
  have hI := hV.mul (hI₀.sub hI₁)
  apply hI.congr_of_eventuallyEq
  filter_upwards [(isOpen_curveParameterDomain d).mem_nhds hp] with q hq
  have h₀ := integrableOn_curveWeight_power hd hq hσ 0
  have h₁ := integrableOn_curveWeight_power (show 0 < d+1 by omega) (hdom q hq) hσ 0
  simp only [pow_zero,one_mul] at h₀ h₁
  have hscale : q.2.2*((d+1 : ℕ) : ℝ)/(d : ℝ) = q.2.2*C := by unfold C; ring
  have h₁' : IntegrableOn (fun a => curveWeight (d+1) q.1 q.2.1
      (q.2.2*((d+1 : ℕ) : ℝ)/(d : ℝ)) (σ*a)) (Ioi 0) := by
    rw [hscale]
    exact h₁
  have hh := integral_tau_mul_curveWeight_eq_difference hd q hq hσ h₀ h₁'
  rw [hscale] at hh
  exact hh

end Chord.AnalyticKernel
