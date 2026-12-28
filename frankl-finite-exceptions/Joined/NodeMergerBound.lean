module

public import Joined.NodeMergerPower

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_merger_bound (h M B e A q P S r T C z J x : ℝ) (hh : 2 < h) (hu : h < 256/127)
    (hm : 1 ≤ M) (hb : 1 ≤ B) (ha : 0 ≤ A) (hq : 0 < q) (hp : 0 < P) (hr : 0 < r)
    (ht : 0 ≤ T) (hc : 0 ≤ C) (hz : z ≤ J*r/q+1) (he : 0 ≤ e) (he' : e ≤ B) :
    let D := A*B+e
    let V := (92/3 : ℝ)*((2*M)^(h-1)*(q^3*D))^(2/h)/q
    let W := 5*(92/3:ℝ)*(1+q^3*(A+1))/q
    x ≤ z/r + 5*D + C/P^2*(5*V + T*(S^2 + P^2/r)) →
    x ≤ J/q + 5*A*B + 5*e +
      (1/r + C*(W*((2*M)^(3/2:ℝ)/P^2) + T*((S/P)^2+1/r)))*B := by
  intro D V W hx
  have hd : 0 ≤ D := by unfold D;positivity
  have hd' : D ≤ (A+1)*B := by unfold D;linarith
  have hw : 5*V ≤ W*(2*M)^(3/2:ℝ)*B := by
    have h := node_merger_power h M B D (A+1) q hh hu hm hb hd hd' hq
    unfold V W
    field_simp
    <;> simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have hz' : z/r ≤ J/q + 1/r := by
    rw [div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne',div_mul_eq_mul_div]
    exact hz
  have h₁ : 1/r ≤ 1/r*B := le_mul_of_one_le_right (by positivity) hb
  have h₂ := le_mul_of_one_le_right (show 0 ≤ T*(S^2+P^2/r) by positivity) hb
  apply hx.trans
  calc
    _ ≤ J/q + 1/r*B + 5*D + C/P^2*(W*(2*M)^(3/2:ℝ)*B + T*(S^2+P^2/r)*B) := by
      exact add_le_add (add_le_add_left (hz'.trans (by gcongr)) _)
        (mul_le_mul_of_nonneg_left (add_le_add hw h₂) (by positivity))
    _ = _ := by unfold D;field_simp;ring

end Window.Pairs
