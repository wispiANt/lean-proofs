module

public import Harmonic.Finite
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

abbrev Ω := ball (0 : ℂ) (2/3)

theorem oz : (0:ℂ) ∈ Ω := mem_ball_self (by norm_num)
theorem subD : Ω ⊆ D := ball_subset_ball (by norm_num)

variable {U V : ℂ → ℂ}

/-- Wherever U' is nonzero, a holomorphic multiple of the conjugate
of U must have vanishing holomorphic coefficient. -/
theorem vanish_factor {W : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ U z)
    (hw : DifferentiableAt ℂ W z) (hn : deriv U z ≠ 0)
    (hd : DifferentiableAt ℂ (fun x => conj (U x)*W x) z) : W z = 0 := by
  by_contra h
  have hc : DifferentiableAt ℂ (fun x => conj (U x)) z := by
    refine (hd.div hw h).congr_of_eventuallyEq ?_
    filter_upwards [hw.continuousAt.eventually_ne h] with x hx
    exact (mul_div_cancel_right₀ _ hx).symm
  have H := planarWirtingerDerivBar_add_conj (h := fun _ => 0) (differentiableAt_const 0) hu
  simp only [zero_add] at H
  rw [planarWirtingerDerivBar_of_differentiableAt hc] at H
  exact (map_ne_zero _ |>.mpr hn) H.symm

theorem riccati (hv : AnalyticOnNhd ℂ V Ω) (h0 : V 0 = 0)
    (he : ∀ z ∈ Ω, deriv V z = V z^2/2) : EqOn V 0 Ω := by
  let d := fun z => 1 + z*V z/2
  have hd : ContinuousAt d 0 := by
    have h := (hv 0 oz).continuousAt
    unfold d
    fun_prop
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), d z ≠ 0 :=
    hd.eventually_ne (by simp [d])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds oz) hne)
  have hh (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
      HasDerivAt (fun x => V x / d x) 0 z := by
    have a := (hv z (hs hz).1).differentiableAt.hasDerivAt
    have H := a.div ((((hasDerivAt_id' z).mul a).div_const 2).const_add 1) (hs hz).2
    convert H using 1
    rw [he z (hs hz).1]
    simp only [Pi.mul_apply]
    ring
  refine hv.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected oz ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : (0 : ℂ) ∈ ball 0 r)] with z hz
  have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (fun x hx => (hh x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hh x hx).deriv) hz (mem_ball_self hr)
  simp only [h0, zero_div] at H
  exact (div_eq_zero_iff.mp H).resolve_right (hs hz).2

theorem rigid (hu : AnalyticOnNhd ℂ U Ω) (hv : AnalyticOnNhd ℂ V Ω)
    (h0 : U 0 = 0) (h1 : deriv U 0 = 1) (h2 : deriv (deriv U) 0 = 0)
    (he : ∀ z ∈ Ω, deriv V z = V z^2/2)
    (hh : DifferentiableOn ℂ
      (fun z => conj (U z) * (V z*deriv U z - deriv (deriv U) z)) Ω) :
    EqOn U id Ω := by
  let W := fun z => V z*deriv U z - deriv (deriv U) z
  have hw : AnalyticOnNhd ℂ W Ω := (hv.mul hu.deriv).sub hu.deriv.deriv
  have hw0 : EqOn W 0 Ω := by
    refine hw.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected oz ?_
    filter_upwards [isOpen_ball.mem_nhds oz,
      (hu 0 oz).deriv.continuousAt.eventually_ne (h1.trans_ne one_ne_zero)] with z hz hn
    exact vanish_factor (hu z hz).differentiableAt (hw z hz).differentiableAt hn
      (hh.differentiableAt (isOpen_ball.mem_nhds hz))
  have hv0 : V 0 = 0 := by simpa [W,h1,h2] using hw0 oz
  have hV := riccati hv hv0 he
  have hU : EqOn (deriv (deriv U)) 0 Ω := by
    intro z hz
    simpa [W,hV hz] using hw0 hz
  have hU' (z : ℂ) (hz : z ∈ Ω) : deriv U z = 1 :=
    (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      hu.deriv.differentiableOn hU hz oz).trans h1
  have hd : EqOn (deriv (U - id)) 0 Ω := by
    intro z hz
    rw [deriv_sub (hu z hz).differentiableAt differentiableAt_id, hU' z hz]
    simp
  intro z hz
  have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (hu.differentiableOn.sub differentiableOn_id) hd hz oz
  simpa [h0, sub_eq_zero] using H

end Harmonic
