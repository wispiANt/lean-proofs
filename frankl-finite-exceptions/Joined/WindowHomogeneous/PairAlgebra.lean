module

public import Mathlib.Tactic

@[expose] public section

/-! The last step of Proposition 17.1, with the estimates of 17.2 and (17.2) as hypotheses. -/

namespace WindowHomogeneous

/-- `H = EZ²`, `z = EZZ'`, `Y = ‖S-V(U)‖₂`, `w = ‖E[Z|𝒰]‖₂`, `p = 𝔭`, `g = δ𝖦+τ`.
From `Y² ≤ 2H+2z+e`, `EYZ ≥ H+z-e`, `|z| ≤ κH+Cp`, `w ≤ (1/2+κ)√H+C√p`,
`EYZ ≤ Yw+C√(Hg)` and `e ≤ κH+Cp` follows `H ≤ C'(p+g)`. -/
theorem pair_absorb {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ H z Y w p g e t : ℝ, 0 ≤ H → 0 ≤ Y → 0 ≤ w → 0 ≤ p → 0 ≤ g →
      Y^2 ≤ 2*H+2*z+e → H+z-e ≤ t → |z| ≤ H/100+C*p → e ≤ H/100+C*p →
      w ≤ (1/2+1/100)*Real.sqrt H+C*Real.sqrt p →
      t ≤ Y*w+C*Real.sqrt (H*g) → H ≤ C'*(p+g) := by
  refine ⟨10000*C^2,by positivity,?_⟩
  intro H z Y w p g e t hH hY hw hp hg h₁ h₂ h₃ h₄ h₅ h₆
  have hz := abs_le.mp h₃
  set x := Real.sqrt H
  set y := Real.sqrt p
  set u := Real.sqrt g
  have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hx : x^2 = H := Real.sq_sqrt hH
  have hy : y^2 = p := Real.sq_sqrt hp
  have hu : u^2 = g := Real.sq_sqrt hg
  rw [Real.sqrt_mul hH] at h₆
  have hC₀ : 0 ≤ C := by linarith
  have hCp : C*p ≤ (C*y)^2 := by
    rw [mul_pow,hy]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  -- `Y ≤ 1.43x+2Cy`
  have hYb : Y ≤ 143/100*x+2*(C*y) := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have : Y^2 ≤ 203/100*x^2+3*(C*y)^2 := by rw [hx]; linarith
    nlinarith [mul_nonneg hx₀ (mul_nonneg hC₀ hy₀),sq_nonneg (C*y)]
  have hYw : Y*w ≤ (143/100*x+2*(C*y))*((1/2+1/100)*x+C*y) :=
    mul_le_mul hYb h₅ hw (by positivity)
  have hmain : 98/100*x^2 ≤ (143/100*x+2*(C*y))*((1/2+1/100)*x+C*y)+2*(C*y)^2+x*(C*u) := by
    rw [hx]
    have : C*(x*u) = x*(C*u) := by ring
    linarith [hz.1]
  have hfin : x^2 ≤ 10000*((C*y)^2+(C*u)^2) := by
    nlinarith [sq_nonneg (x-50*(C*y)),sq_nonneg (x-50*(C*u)),sq_nonneg (C*y),sq_nonneg (C*u)]
  calc
    H = x^2 := hx.symm
    _ ≤ _ := hfin
    _ = _ := by rw [mul_pow,mul_pow,hy,hu]; ring

end WindowHomogeneous
