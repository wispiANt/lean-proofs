module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- The root exceptional probability in the repaired §31.4b pays the
integral cutoff step by a uniform finite inequality. A quadratic clip
already bounds the paper's clip of order P^(1.1). -/
theorem root_tail_absorption (r P δ L m : ℝ)
    (hr : 1 ≤ r) (hP : 1 ≤ P) (hδ : 0 < δ) (hL : 0 ≤ L) (hL₂ : L ≤ P^2)
    (ht : 40 ≤ δ*P) (hlarge : 12 ≤ (δ/40)^3*P)
    (hm : m ≤ δ*P/20) :
    (r*L+1) * Real.exp (r*m-r*δ*P/10) ≤ 1 := by
  let t := δ*P/40
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have hr₀ : 0 ≤ r := by linarith
  have hpoly : 1+P^2 ≤ t^3 / 6 := by
    have hh := mul_le_mul_of_nonneg_right hlarge (sq_nonneg P)
    have hp : 1 ≤ P^2 := one_le_pow₀ hP
    dsimp [t]
    nlinarith only [hh,hp]
  have hexp : t^3/6 ≤ Real.exp t := by
    have hh := Real.pow_div_factorial_le_exp t ht₀ 3
    norm_num [Nat.factorial] at hh
    exact hh
  have hLexp : 1+L ≤ Real.exp t :=
    (add_le_add le_rfl hL₂).trans (hpoly.trans hexp)
  have hrExp := Real.add_one_le_exp r
  have hExp : r*L+1 ≤ Real.exp (r+t) := by
    rw [Real.exp_add]
    calc
      _ ≤ (r+1)*(1+L) := by linarith
      _ ≤ _ := mul_le_mul hrExp hLexp (by positivity) (Real.exp_pos _).le
  have htotal : r+t+(r*m-r*δ*P/10) ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left ht₁ hr₀
    have h₂ := mul_le_mul_of_nonneg_right hr ht₀
    have h₃ := mul_le_mul_of_nonneg_left hm hr₀
    dsimp [t] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃]
  calc
    _ ≤ Real.exp (r+t)*Real.exp (r*m-r*δ*P/10) :=
      mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
    _ = Real.exp (r+t+(r*m-r*δ*P/10)) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr htotal

end
end Window.Pairs
