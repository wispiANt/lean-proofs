module

public import Joined.Recover.NearestBridgeWidth

@[expose] public section

open Diffuse

namespace Window.Recover

theorem log_two_add_scale {x k : ℝ} (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hLog : 1 ≤ Real.log (2+x)) :
    Real.log (2+k*x) ≤ k*Real.log (2+x) := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hx' : 0 < 2+x := by linarith only [hx]
  have he : 2+k*x ≤ k*(2+x) := by nlinarith only [hk]
  calc
    _ ≤ Real.log (k*(2+x)) := Real.log_le_log (by positivity) he
    _ = Real.log k+Real.log (2+x) := Real.log_mul hk'.ne' hx'.ne'
    _ ≤ (k-1)+Real.log (2+x) := by linarith only [Real.log_le_sub_one_of_pos hk']
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hLog (sub_nonneg.mpr hk)]

/-- Uniform control of the coupling error in §9(1), including cuts far
beyond the nearest-width window. -/
theorem log_width_error_budget {n j t u r W A C : ℝ}
    (hn : 0 < n) (hj : 0 ≤ j) (hjn : j ≤ n) (ht : 0 < t) (hu : 0 ≤ u) (hr : 0 < r)
    (hW : 1 ≤ Real.log (2+4*W)) (hW₀ : 5 ≤ W)
    (hCenter : r*W = n*t/(2*t+u)) (hA : 0 ≤ A) (hC : 0 ≤ C)
    {l : ℝ} (hl : 0 ≤ l) (hlj : l ≤ j) :
    r*(C*(A*Real.log W+Real.log (2+l/r))) ≤
      C*(A+2)*(Real.log W/(t/r))*(t+u*j/n) := by
  let w := r*W
  let b := Real.log W
  have hw : 0 < w := mul_pos hr (by linarith only [hW₀])
  have hb : 0 ≤ b := Real.log_nonneg (by linarith only [hW₀])
  have htu : 0 < 2*t+u := by linarith only [ht,hu]
  have hCn : (2*t+u)*w=n*t := by
    rw [mul_comm]
    exact ((div_eq_iff htu.ne').mp hCenter.symm).symm
  have hLogJ : Real.log (2+l/r) ≤ Real.log (2+j/r) :=
    Real.log_le_log (by positivity) (by linarith only [div_le_div_of_nonneg_right hlj hr.le])
  have hBound : Real.log (2+4*W) ≤ 2*b := by
    have he : 2+4*W ≤ W^2 := by
      have hh := mul_le_mul_of_nonneg_right (show 1 ≤ W-4 by linarith only [hW₀])
        (show 0 ≤ W by linarith only [hW₀])
      nlinarith only [hh,hW₀]
    exact (Real.log_le_log (by linarith only [hW₀]) he).trans_eq (by rw [Real.log_pow]; norm_num [b])
  have hβ : 0 ≤ b/(t/r) := div_nonneg hb (div_nonneg ht.le hr.le)
  have htn : t ≤ t+u*j/n := le_add_of_nonneg_right (by positivity)
  have hCutVis : (4*w)/r = 4*W := by dsimp [w]; field_simp [hr.ne']
  change _ ≤ C*(A+2)*(b/(t/r))*(t+u*j/n)
  by_cases hsmall : j ≤ 4*w
  · have hh : Real.log (2+j/r) ≤ Real.log (2+4*W) := by
      apply Real.log_le_log (by positivity)
      rw [← hCutVis]
      linarith only [div_le_div_of_nonneg_right hsmall hr.le]
    have h₁ := mul_le_mul_of_nonneg_left ((hLogJ.trans hh).trans hBound)
      (show 0 ≤ r*C by positivity)
    have h₂ := mul_le_mul_of_nonneg_left htn (show 0 ≤ C*(A+2)*(b/(t/r)) by positivity)
    have hEq : (b/(t/r))*t = r*b := by field_simp [hr.ne',ht.ne'] <;> ring
    rw [mul_assoc _ _,hEq] at h₂
    nlinarith only [h₁,h₂]
  · let k := j/(4*w)
    have hk : 1 ≤ k := (le_div_iff₀ (by positivity : 0 < 4*w)).mpr (by linarith only [hsmall])
    have hkw : k*(4*w)=j := div_mul_cancel₀ _ (by positivity : 0 < 4*w).ne'
    have he : k*(4*W)=j/r := by
      apply (eq_div_iff hr.ne').mpr
      dsimp [w] at hkw
      nlinarith only [hkw]
    have h₁ := log_two_add_scale (x := 4*W) (by linarith only [hW₀]) hk hW
    rw [he] at h₁
    have h₂ := (hLogJ.trans h₁).trans (mul_le_mul_of_nonneg_left hBound
      (zero_le_one.trans hk))
    have hN : 4*w < n := lt_of_lt_of_le (lt_of_not_ge hsmall) hjn
    have hU : 2*t ≤ u := by
      have h := mul_lt_mul_of_pos_left hN ht
      apply le_of_mul_le_mul_right _ hw
      nlinarith only [h,hCn]
    have hTilt : n*t ≤ 2*u*w := by nlinarith only [hCn,mul_le_mul_of_nonneg_right hU hw.le]
    have hBarrier : k*t ≤ t+u*j/n := by
      have ht' := mul_le_mul_of_nonneg_left hTilt (zero_le_one.trans hk)
      have hu' := mul_nonneg hu hj
      apply le_of_mul_le_mul_right _ hn
      rw [add_mul,div_mul_cancel₀ _ hn.ne']
      nlinarith only [ht', congrArg (fun x => u*x) hkw, hu',mul_nonneg hn.le ht.le]
    have hAdd := mul_le_mul_of_nonneg_right hk (mul_nonneg hA hb)
    have hErr : A*b+Real.log (2+l/r) ≤ k*(A+2)*b := by nlinarith only [h₂,hAdd]
    have hh := mul_le_mul_of_nonneg_left hErr (show 0 ≤ r*C by positivity)
    have hScale := mul_le_mul_of_nonneg_left hBarrier (show 0 ≤ C*(A+2)*(b/(t/r)) by positivity)
    have hEq : (b/(t/r))*t = r*b := by field_simp [hr.ne',ht.ne'] <;> ring
    have hScale' : r*C*(k*(A+2)*b) ≤ C*(A+2)*(b/(t/r))*(t+u*j/n) := by
      refine (show r*C*(k*(A+2)*b)=C*(A+2)*k*((b/(t/r))*t) from by rw [hEq]; ring).le.trans ?_
      nlinarith only [hScale]
    exact (show r*(C*(A*b+Real.log (2+l/r)))=r*C*(A*b+Real.log (2+l/r)) by ring) ▸
      hh.trans hScale'

end Window.Recover
