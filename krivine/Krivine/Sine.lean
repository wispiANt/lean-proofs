module
public import Krivine.Germ
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
namespace Krivine
open PowerSeries Filter Topology

lemma germ_slope_one :
    (fun w : ℂ => Complex.cos w / Complex.sqrt (1 - 1 * Complex.sin w ^ 2)) =ᶠ[𝓝 0]
      (fun _ => (1 : ℂ)) := by
  let u := fun w : ℂ => Complex.sqrt (1 - 1 * Complex.sin w ^ 2)
  have hu : ContinuousAt u 0 := by
    have hr : ContinuousAt (fun w : ℂ => 1 - 1 * Complex.sin w ^ 2) 0 := by fun_prop
    exact (Complex.differentiableAt_sqrt (by simp : (1 - 1 * Complex.sin 0 ^ 2) ∈
      Complex.slitPlane)).continuousAt.comp (f := fun w : ℂ => 1 - 1 * Complex.sin w ^ 2) hr
  have hc : ContinuousAt Complex.cos 0 := Complex.continuous_cos.continuousAt
  have hz : u 0 = 1 := by simp [u]
  filter_upwards [hu.eventually_ne (by simp [hz] : u 0 ≠ 0),
    (hc.add hu).eventually_ne (by simp [hz] : Complex.cos 0 + u 0 ≠ 0)] with w hn hsum
  apply (div_eq_one_iff_eq hn).2
  have hsq : u w ^ 2 = 1 - 1 * Complex.sin w ^ 2 := by
    unfold u Complex.sqrt
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hprod : (Complex.cos w - u w) * (Complex.cos w + u w) = 0 := by
    rw [mul_comm, ← sq_sub_sq, hsq]
    linear_combination Complex.cos_sq_add_sin_sq w
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum)

theorem sine_right : subst (jet Complex.sin) (Probe.F 1) = X := by
  apply eq_of_derivative
  · rw [jet_slope_atom, jet_congr germ_slope_one, jet_one, derivative_X]
  · rw [sin_subst_const, atom_const, constantCoeff_X]

theorem sine_inverse {c : PowerSeries ℝ} (hc : Inverts 1 1 c)
    (he : (f 1 1).map Complex.ofRealHom = Probe.F 1) :
    c.map Complex.ofRealHom = jet Complex.sin := by
  have hs := HasSubst.of_constantCoeff_zero' (forward 1 1).1
  have hr := congrArg (PowerSeries.map Complex.ofRealHom) hc.2.2
  rw [map_X] at hr
  have hr := (PowerSeries.map_subst hs (h := Complex.ofRealHom) c).symm.trans hr
  change subst ((f 1 1).map Complex.ofRealHom) (c.map Complex.ofRealHom) = X at hr
  rw [he] at hr
  have e := congrArg (subst (jet Complex.sin)) hr
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (atom_const 1)) sin_subst,
    sine_right, X_subst, subst_X sin_subst] at e
  exact e

theorem sine_coeffs {c : PowerSeries ℝ} (hc : Inverts 1 1 c)
    (he : (f 1 1).map Complex.ofRealHom = Probe.F 1) : SineCoeffs c := by
  have h := sine_inverse hc he
  intro i
  constructor
  · apply Complex.ofReal_injective
    have e := congrArg (coeff (2*i)) h
    simpa [coeff_map, jet, coeff_mk, Complex.iteratedDeriv_even_sin] using e
  · apply Complex.ofReal_injective
    have e := congrArg (coeff (2*i+1)) h
    simpa [coeff_map, jet, coeff_mk, Complex.iteratedDeriv_odd_sin] using e

theorem sine_sum {c : PowerSeries ℝ} (h : SineCoeffs c) (r : ℝ) :
    HasSum (term c r) (Real.sinh r) := by
  have he : HasSum (fun n => term c r (2*n)) (Real.sinh r) := by
    convert Real.hasSum_sinh r using 1
    funext n
    rw [term, (h n).2]
    simp [div_eq_mul_inv, mul_comm]
  have ho : HasSum (fun n => term c r (2*n+1)) 0 := by
    convert (hasSum_zero (α := ℝ) (β := ℕ)) using 1
    funext n
    rw [term, show 2*n+1+1 = 2*(n+1) by omega, (h (n+1)).1]
    simp
  simpa using HasSum.even_add_odd (f := term c r) he ho

end Krivine
