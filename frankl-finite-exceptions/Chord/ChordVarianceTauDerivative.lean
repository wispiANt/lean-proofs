module

import all Mathlib.Basic.Real.Basic
public import Chord.ChordDifferentiableMoments
public import Chord.ChordIntegratedDifferential
public import Chord.ChordCurveSecondWeight
public import Chord.IntegralDerivativeFiniteProducts

@[expose] public section

/-! The derivative of the first τ moment along a deficit path at
fixed mean, via consecutive dimensions at the same scaled variance. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem hasDerivAt_halfIntegral_tau_variancePath {d : ℕ} (hd : 0 < d) {m V D σ : ℝ}
    {G : ℝ → ℝ} (hp : (m,G V,V) ∈ curveParameterDomain d) (hσ : |σ| = 1)
    (hG : HasDerivAt G D V) :
    HasDerivAt (fun t => ∫ a in Ioi 0, curveTau d m t (σ*a)*curveWeight d m (G t) t (σ*a))
      (∫ a in Ioi 0, curveTau d m V (σ*a)*curveSlope d m (G V) V 0 D 1 (σ*a)-
        (1/(d : ℝ))*(curveTau d m V (σ*a))^2*curveWeight d m (G V) V (σ*a)) V := by
  let C : ℝ := ((d+1 : ℕ) : ℝ)/(d : ℝ)
  let P (t : ℝ) : CurveParameters := (m,G t,t)
  let S (t : ℝ) : CurveParameters := (m,G t,C*t)
  let F (t a : ℝ) := curveWeight d m (G t) t (σ*a)
  let H (t a : ℝ) := curveWeight (d+1) m (G t) (C*t) (σ*a)
  let F' (a : ℝ) := curveSlope d m (G V) V 0 D 1 (σ*a)
  let H' (a : ℝ) := curveSlope (d+1) m (G V) (C*V) 0 D C (σ*a)
  let R (t : ℝ) := (d : ℝ)/t
  have hC : 0 < C := by unfold C; positivity
  have hV := hp.2.2
  have hp' : S V ∈ curveParameterDomain (d+1) := by
    have hm := hp.1
    have hδ := hp.2.1
    refine ⟨hm,⟨?_,?_⟩,mul_pos hC hV⟩
    · change -((d+1 : ℕ) : ℝ)*(1-m) < G V
      push_cast
      linarith only [hδ.1,sub_pos.mpr hm.2]
    · change G V < 1+((d+1 : ℕ) : ℝ)*m
      push_cast
      linarith only [hδ.2,hm.1]
  have hP : HasDerivAt P (0,D,1) V :=
    (hasDerivAt_const V m).prodMk (hG.prodMk (hasDerivAt_id V))
  have hS : HasDerivAt S (0,D,C) V := by
    have hCV : HasDerivAt (fun t : ℝ => C*t) C V := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id V).const_mul C
    exact (hasDerivAt_const V m).prodMk (hG.prodMk hCV)
  have hD₀ := (halfIntegral_differential_on_domain hd (P V) hp hσ).1.comp_hasDerivAt V hP
  have hD₁ := (halfIntegral_differential_on_domain (show 0 < d+1 by omega) (S V) hp' hσ).1.comp_hasDerivAt V hS
  have hDerF : HasDerivAt (fun t => ∫ a in Ioi 0, F t a) (∫ a in Ioi 0, F' a) V := by
    rw [halfIntegralDifferential_apply hd hp hσ] at hD₀
    exact hD₀
  have hDerH : HasDerivAt (fun t => ∫ a in Ioi 0, H t a) (∫ a in Ioi 0, H' a) V := by
    rw [halfIntegralDifferential_apply (show 0 < d+1 by omega) hp' hσ] at hD₁
    exact hD₁
  have hIP : ∀ᶠ t in 𝓝 V, P t ∈ curveParameterDomain d :=
    (hP.continuousAt.eventually_mem ((isOpen_curveParameterDomain d).mem_nhds hp))
  have hIS : ∀ᶠ t in 𝓝 V, S t ∈ curveParameterDomain (d+1) :=
    (hS.continuousAt.eventually_mem ((isOpen_curveParameterDomain (d+1)).mem_nhds hp'))
  have hIF : ∀ᶠ t in 𝓝 V, IntegrableOn (F t) (Ioi 0) := hIP.mono fun _ ht => by
    simpa only [pow_zero,one_mul] using integrableOn_curveWeight_power hd ht hσ 0
  have hIH : ∀ᶠ t in 𝓝 V, IntegrableOn (H t) (Ioi 0) := hIS.mono fun _ ht => by
    simpa only [pow_zero,one_mul] using integrableOn_curveWeight_power (show 0 < d+1 by omega) ht hσ 0
  have hIF' : IntegrableOn F' (Ioi 0) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ ((0,D,1) : CurveParameters)).integrable_comp
      (integrableOn_curveDifferential hd hp hσ)
    simpa only [Function.comp_apply,ContinuousLinearMap.apply_apply,curveDifferential_apply,IntegrableOn] using h
  have hIH' : IntegrableOn H' (Ioi 0) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ ((0,D,C) : CurveParameters)).integrable_comp
      (integrableOn_curveDifferential (show 0 < d+1 by omega) hp' hσ)
    simpa only [Function.comp_apply,ContinuousLinearMap.apply_apply,curveDifferential_apply,IntegrableOn] using h
  have hR : HasDerivAt R (-(d : ℝ)/V^2) V := by
    have h := (hasDerivAt_inv hV.ne').const_mul (d : ℝ)
    convert h using 1 <;> simp [R,div_eq_mul_inv,Pi.inv_apply] <;> ring
  have hDerivative := hasDerivAt_integral_const_mul_sub_from_integral_derivatives
    (μ := volume.restrict (Ioi 0)) hIF hIH hIF' hIH' hDerF hDerH hR
  have he (t a : ℝ) (ht : 0 < t) :
      curveTau d m t (σ*a)*F t a = R t*(F t a-H t a) := by
    have hs : C*t = t*((d+1 : ℕ) : ℝ)/(d : ℝ) := by unfold C; ring
    unfold F H R
    rw [hs]
    exact curveTau_mul_curveWeight_eq_difference hd m (G t) (σ*a) ht
  have hE (a : ℝ) :
      curveTau d m V (σ*a)*F' a-(1/(d : ℝ))*(curveTau d m V (σ*a))^2*F V a =
        (-(d : ℝ)/V^2)*(F V a-H V a)+R V*(F' a-H' a) := by
    have hF := hasDerivAt_curveWeight_parameters hd.ne' (s := σ*a)
      (hasDerivAt_const V m) hG (hasDerivAt_id V) hV.le
    have hH := hasDerivAt_curveWeight_parameters (show d+1 ≠ 0 by omega) (s := σ*a)
      (hasDerivAt_const V m) hG ((hasDerivAt_id V).const_mul C) (mul_nonneg hC.le hV.le)
    have hτ := hasDerivAt_curveTau_variance (d := d) m (σ*a) (V := 0) (W := 1) (r := V)
      (by simpa using hV.le)
    simp only [mul_one,zero_add] at hτ hH
    have h₀ := hτ.mul hF
    have h₁ := hR.mul (hF.sub hH)
    have hEq : (fun t => curveTau d m t (σ*a)*F t a) =ᶠ[𝓝 V] fun t => R t*(F t a-H t a) :=
      (lt_mem_nhds hV).mono fun t ht => he t a ht
    have h₀' : HasDerivAt (fun t => curveTau d m t (σ*a)*F t a)
        (curveTau d m V (σ*a)*F' a-(1/(d : ℝ))*(curveTau d m V (σ*a))^2*F V a) V := by
      convert h₀ using 1
      · rfl
      · simp only [F,F',curveSlope,id_eq]
        ring
    have h₁' : HasDerivAt (fun t => R t*(F t a-H t a))
        ((-(d : ℝ)/V^2)*(F V a-H V a)+R V*(F' a-H' a)) V := by
      convert h₁ using 1
      · rfl
      · simp only [F,H,F',H',curveSlope,Pi.sub_apply,id_eq]
        ring
    exact (h₀'.congr_of_eventuallyEq hEq.symm).unique h₁'
  simp_rw [← hE] at hDerivative
  apply hDerivative.congr_of_eventuallyEq
  exact (lt_mem_nhds hV).mono (fun t ht => integral_congr_ae (Eventually.of_forall fun a => he t a ht))

end Chord.AnalyticKernel
