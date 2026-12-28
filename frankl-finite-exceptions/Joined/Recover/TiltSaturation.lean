module

public import Joined.Recover.TiltPenaltySmall

@[expose] public section

namespace Window.Recover

set_option maxHeartbeats 950000 in
/-- Compare the tilted count with the pure benchmark and the retained
fraction. The comparison forces the squared tilt times the volume to
be small. -/
theorem tilt_saturation {η v d f P den q : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1/40) (hv : 0 < v) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hP : 0 < P) (hden : 0 < den) (hq : 0 ≤ q)
    (hBench : (1-η)*P ≤ 2*v*d)
    (hRetained : (1-η)*d ≤ f)
    (hDen : (2-η)*v ≤ den)
    (hTilted : f ≤ P/den*(η+Real.exp η*Real.exp (-(3/8 : ℝ)*q)+η)) :
    q ≤ 128*η := by
  have hOne : 0 ≤ 1-η := by linarith only [hη']
  have hTwo : 0 ≤ 2-η := by linarith only [hη']
  have hF : (1-η)^2*P ≤ 2*v*f := by
    have h₁ := mul_le_mul_of_nonneg_left hBench hOne
    have h₂ := mul_le_mul_of_nonneg_left hRetained (show 0 ≤ 2*v by positivity)
    nlinarith only [h₁,h₂]
  have hL : (1-η)^2*(1-η/2) ≤ f*den/P := by
    rw [le_div_iff₀ hP]
    have h₁ := mul_le_mul_of_nonneg_right hF (show 0 ≤ 1-η/2 by linarith only [hη'])
    have h₂ := mul_le_mul_of_nonneg_left hDen hf
    nlinarith only [h₁,h₂]
  have hPoly : 1-3*η ≤ (1-η)^2*(1-η/2) := by
    have he : η^3 ≤ η^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith only [hη']) (sq_nonneg η)]
    nlinarith only [hη,he,sq_nonneg η]
  have hU : f*den/P ≤ η+Real.exp η*Real.exp (-(3/8 : ℝ)*q)+η := by
    apply (div_le_iff₀ hP).mpr
    have h := mul_le_mul_of_nonneg_right hTilted hden.le
    have he : P/den*(η+Real.exp η*Real.exp (-(3/8 : ℝ)*q)+η)*den =
        (η+Real.exp η*Real.exp (-(3/8 : ℝ)*q)+η)*P := by
      field_simp [hden.ne'] <;> ring
    exact h.trans_eq he
  have h := (hPoly.trans hL).trans hU
  have hExp : Real.exp η ≤ Real.exp (5*η) := Real.exp_le_exp.mpr (by linarith only [hη])
  have hMul := mul_le_mul_of_nonneg_right hExp (Real.exp_pos (-(3/8 : ℝ)*q)).le
  have hh : 1-5*η ≤ Real.exp (5*η)*Real.exp (-((3/8 : ℝ)*q))+5*η := by
    rw [show -((3/8 : ℝ)*q)=-(3/8 : ℝ)*q by ring]
    linarith only [h,hMul,hη]
  have hSmall := tilt_penalty_small (show 0 ≤ (3/8 : ℝ)*q by positivity)
    (show 0 ≤ 5*η by positivity) (show 5*η ≤ 1/8 by linarith only [hη']) hh
  linarith only [hSmall,hη]

end Window.Recover
