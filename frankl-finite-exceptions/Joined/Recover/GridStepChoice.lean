module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The exponentially small oscillation loss absorbs the number
of grid cells as the step size tends to zero. -/
theorem exists_small_grid_step {H S ε η : ℝ} (hH : 0 < H) (hS : 0 < S)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ ς : ℝ, 0 < ς ∧ ς ≤ 1 ∧ 6*ς ≤ ε ∧
      (72*H/ς+4)*(2*S+3)*Real.exp (3*(S+1))*(2*Real.exp (-(ε^2/(1728*ς)))) < η := by
  let c := ε^2/1728
  let A := (2*S+3)*Real.exp (3*(S+1))*2
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun x : ℝ => x*Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h : Tendsto (fun x : ℝ => A*((72*H/c)*(x*Real.exp (-x))+4*Real.exp (-x))) atTop (𝓝 0) := by
    have hL := (tendsto_const_nhds (x := 72*H/c)).mul h1
    have hR := (tendsto_const_nhds (x := (4 : ℝ))).mul h0
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := A)).mul (hL.add hR)
  obtain ⟨x,hx,hxC,hxε⟩ := (h.eventually_lt_const hη
    |>.and ((eventually_ge_atTop c).and (eventually_ge_atTop (6*c/ε)))).exists
  have hx₀ : 0 < x := hc.trans_le hxC
  let ς := c/x
  have hς : 0 < ς := div_pos hc hx₀
  refine ⟨ς,hς,(div_le_one hx₀).mpr hxC,?_,?_⟩
  · have hh := (div_le_iff₀ hε).mp hxε
    dsimp [ς]
    rw [← mul_div_assoc,div_le_iff₀ hx₀]
    nlinarith only [hh]
  · convert hx using 1
    have he : ε^2/(1728*ς)=x := by dsimp [ς,c]; field_simp [hε.ne',hx₀.ne']
    rw [he]
    dsimp [ς,A]
    field_simp [hc.ne',hx₀.ne'] <;> ring

end Window.Recover
