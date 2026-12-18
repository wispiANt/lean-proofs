module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Nikiforov.Balanced

/-- Contribution of a single unit eigenvector, with coordinates a and b.
This definition does not divide by a spectral gap. -/
def weight (x y l a b : ℝ) := l^2 / (x-y) * (b^2/y - a^2/x)

variable {x y l a b c : ℝ}

theorem poles (hy : 0 < y) (h : y < x)
    (ha : (l+x)*a = Real.sqrt x*c) (hb : (l+y)*b = Real.sqrt y*c) :
    (l = -x → c = 0 ∧ b = 0 ∧ weight x y l a b ≤ 0) ∧
    (l = -y → c = 0 ∧ a = 0 ∧ 0 ≤ weight x y l a b) := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  constructor
  · rintro rfl
    have hc := (mul_eq_zero.mp (show Real.sqrt x*c = 0 by rw [← ha]; ring)).resolve_left
      (Real.sqrt_pos.2 hx).ne'
    have he := (mul_eq_zero.mp (show (-x+y)*b = 0 by rw [hb,hc,mul_zero])).resolve_left
      (by linarith)
    refine ⟨hc, he, ?_⟩
    rw [weight, he, zero_pow (by decide : 2 ≠ 0), zero_div, zero_sub, mul_neg, neg_nonpos]
    positivity
  · rintro rfl
    have hc := (mul_eq_zero.mp (show Real.sqrt y*c = 0 by rw [← hb]; ring)).resolve_left
      (Real.sqrt_pos.2 hy).ne'
    have he := (mul_eq_zero.mp (show (-y+x)*a = 0 by rw [ha,hc,mul_zero])).resolve_left
      (by linarith)
    refine ⟨hc, he, ?_⟩
    rw [weight, he, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
    positivity

theorem away (hy : 0 < y) (h : y < x)
    (ha : (l+x)*a = Real.sqrt x*c) (hb : (l+y)*b = Real.sqrt y*c)
    (hx' : l+x ≠ 0) (hy' : l+y ≠ 0) :
    weight x y l a b = l^2*c^2*(2*l+x+y)/((l+x)^2*(l+y)^2) := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  rw [weight, (eq_div_iff hx').mpr ((mul_comm _ _).trans ha),
    (eq_div_iff hy').mpr ((mul_comm _ _).trans hb), div_pow, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  field_simp
  ring

/-- Strict positivity in the scaled determinant argument of Omar §6. -/
theorem determinant_margin {A B s h : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hsq : 4*h ≤ s^2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : A ≤ A^2+B^2) :
    0 < h*(h+1)+(2*h^2-2*h-2)*A+(2*h+1)*s*B+(h^2-3*h+2+s^2)*(A^2+B^2) := by
  have h₁ : 0 ≤ (2*h+1)*s*B := by positivity
  have h₂ := mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ A^2+B^2 by positivity)
  have h₃ : 0 < h^2+h+2 := by positivity
  rcases le_total A 1 with hu | hu
  · linarith only [h₁, h₂, mul_nonneg h₃.le (sub_nonneg.mpr hab),
      mul_nonneg hh.le (sub_nonneg.mpr hu), show 0 < h^2 by positivity,
      show 0 ≤ h^2*A by positivity]
  · have hp := sub_nonneg.mpr hu
    linarith only [h₁, h₂, mul_nonneg h₃.le (sq_nonneg B),
      mul_nonneg h₃.le (sq_nonneg (A-1)), mul_nonneg (sq_nonneg h) hp, hp,
      show 0 < h^2 by positivity]

end Nikiforov.Balanced
