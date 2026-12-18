module
public import Krivine.HermiteLagrangeSeries
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

open PowerSeries
namespace Krivine

theorem lagrange : Bridge := by
  intro S C g φ ψ hS h0 hφ hg hleft hright n
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hg0 : constantCoeff g = 0 := by
    have he := congrArg constantCoeff hg
    rw [map_mul, constantCoeff_X] at he
    rw [coeff_zero_eq_constantCoeff_apply] at hφ
    exact (mul_eq_zero.mp he).resolve_right hφ
  have hn : ψ ≠ 0 := by
    intro h
    rw [h, subst_zero_of_constantCoeff_zero hg0] at hleft
    exact X_ne_zero hleft.symm
  have he := congrArg (subst ψ) hg
  rw [subst_mul hs, hleft, subst_X hs] at he
  have hd := congrArg derivative hleft
  rw [derivative_subst hs, derivative_X] at hd
  have h := MetaMathlibExt.hermite_lagrange_inversion φ (C * φ) g ψ hφ hg hleft hright
  rw [subst_mul hs, ← mul_assoc, mul_right_comm, he] at h
  have hm := congrArg (fun z : PowerSeries ℂ => z * derivative ψ) h
  rw [mul_assoc (_ * ψ), hd, mul_one, mul_assoc ψ, mul_comm ψ] at hm
  have ht := mul_right_cancel₀ hn hm
  rw [← hS, ← derivative_subst hs] at ht
  have hc := congrArg (coeff n) ht
  rw [coeff_derivative, coeff_mk, mul_comm, mul_assoc, ← pow_succ', hS] at hc
  exact hc

end Krivine
