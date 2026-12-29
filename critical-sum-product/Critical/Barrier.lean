module
public import Critical.Chord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real
namespace Critical.Gap
local notation "I" => Ioo (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
variable {u w v x k : ℝ}

def scale (k x : ℝ) := k*x/(1-x)

theorem scale_pos (hk : 0 < k) (hx : x ∈ I) : 0 < scale k x :=
  div_pos (mul_pos hk hx.1) (sub_pos.mpr hx.2)

theorem scale_mono (hk : 0 < k) : StrictMonoOn (scale k) I := by
  intro x hx y hy h
  apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).mpr
  nlinarith only [mul_lt_mul_of_pos_left h hk]

theorem scale_deriv (k : ℝ) (hx : x ∈ I) :
    HasDerivAt (scale k) (scale k x/(x*(1-x))) x := by
  have A := hx.1
  have D := sub_pos.mpr hx.2
  convert ((hasDerivAt_id' x).const_mul k).div ((hasDerivAt_id' x).const_sub 1) D.ne' using 1 <;> try rfl
  unfold scale
  field_simp
  ring

theorem scale_pow (hk : 0 < k) (hx : x ∈ I) (v : ℝ) :
    (1-x)*(scale k x)^v = k^v * kernel v (1-v) x := by
  have A := hx.1
  have D := sub_pos.mpr hx.2
  have P := rpow_pos_of_pos D v
  rw [scale,div_rpow (mul_pos hk A).le D.le,mul_rpow hk.le A.le,kernel,rpow_sub D,rpow_one]
  field_simp

theorem H_mul (v : ℝ) (hx : 0 < x) : (x-1)*H v x = x^v-1 := by
  by_cases h : x = 1
  · simp [h]
  rw [H_eq v hx h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

private theorem algebra {z : ℝ} (hz : 0 < z) (hk : 0 < k)
    (rel : z*(1-x) = k*x) (kw : (u+1)*k = w) (v : ℝ) :
    (u-(u+w)*x)*H v z - u*(1-x) + z*(z^v/z^2*E v z⁻¹) =
      (1-x)*z^v*(-u-v+(1+1/k)*E v z⁻¹) := by
  have e : w*x = (u+1)*z*(1-x) := by rw [← kw,mul_assoc,← rel]; ring
  have l : (u-(u+w)*x)*H v z - u*(1-x) = (1-x)*(-u*z^v-z*H v z) := by
    linear_combination -u*(1-x)*H_mul v hz - H v z * e
  rw [l,H_inv v hz]
  field_simp
  linear_combination -E v (1/z)*rel

def diff (u w v k x : ℝ) :=
  kernel u w x * (H v (scale k x) - (1-x)) + Z u w v x

def signTerm (u w v k x : ℝ) :=
  C u w v + k^v*(-u-v+(1+1/k)*E v (scale k x)⁻¹)

theorem diff_deriv (hu : 0 < u) (hw : 0 < w) (hv : v ∈ I) (hk : 0 < k)
    (kw : (u+1)*k = w) (hx : x ∈ I) :
    HasDerivAt (diff u w v k) (kernel (u+v) (w+1-v) x / (x*(1-x))*signTerm u w v k x) x := by
  have A := hx.1
  have D := sub_pos.mpr hx.2
  have hz := scale_pos hk hx
  have dh := (H_deriv v hz).comp x (scale_deriv k hx)
  have d := ((kernel_deriv hx u w).mul (dh.sub ((hasDerivAt_id' x).const_sub 1))).add
    (Z_deriv hu.le hw.le hv hx)
  convert d using 1 <;> try rfl
  have rel : scale k x*(1-x) = k*x := div_mul_cancel₀ _ D.ne'
  have alg := algebra hz hk rel kw v
  rw [scale_pow hk hx v] at alg
  dsimp only [signTerm,Function.comp_apply,Pi.sub_apply]
  rw [kernel_split hx]
  have Y := kernel_cancel hx u w v
  rw [kernel_split hx] at Y
  linear_combination (norm := (field_simp; ring))
    -kernel u w x / (x*(1-x))*alg + (u+w+1)/(x*(1-x))*Y

end Critical.Gap
