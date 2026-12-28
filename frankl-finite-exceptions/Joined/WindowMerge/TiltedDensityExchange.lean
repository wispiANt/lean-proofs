module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Relative factor of a pair whose score gap loses the exchanged
score difference. The arguments include the tilt coefficient. -/
def oneChangedTiltFactor (x q : ℝ) : ℝ :=
  (1+x-q)/(1+x)

theorem one_changed_tilt_factor_error (x q : ℝ) (hx : |x| ≤ 1/2) :
    |oneChangedTiltFactor x q-(1-q)| ≤ 2*|x| * |q| := by
  have hden : 1/2 ≤ 1+x := by linarith only [hx,neg_le_abs x]
  have hden₀ : 0 < 1+x := by linarith
  have h : oneChangedTiltFactor x q-(1-q) = x*q/(1+x) := by
    unfold oneChangedTiltFactor
    field_simp
    ring
  rw [h,abs_div,abs_mul,abs_of_pos hden₀]
  apply (div_le_iff₀ hden₀).2
  nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*|x| * |q| by positivity)]

theorem one_changed_tilt_factor_deviation (x q : ℝ) (hx : |x| ≤ 1/2) :
    |oneChangedTiltFactor x q-1| ≤ 2*|q| := by
  have hden : 1/2 ≤ 1+x := by linarith only [hx,neg_le_abs x]
  have hden₀ : 0 < 1+x := by linarith
  have h : oneChangedTiltFactor x q-1 = (-q)/(1+x) := by
    unfold oneChangedTiltFactor
    field_simp
    ring
  rw [h,abs_div,abs_neg,abs_of_pos hden₀]
  apply (div_le_iff₀ hden₀).2
  nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2*|q| by positivity)]

theorem reversed_tilt_factor_error (q : ℝ) (hq : |q| ≤ 1/2) :
    |(1-q)/(1+q)-(1-2*q)| ≤ 4*q^2 := by
  have hden : 1/2 ≤ 1+q := by linarith only [hq,neg_le_abs q]
  have hden₀ : 0 < 1+q := by linarith
  have h : (1-q)/(1+q)-(1-2*q) = (2*q^2)/(1+q) := by field_simp; ring
  rw [h,abs_div,abs_of_pos hden₀,abs_of_nonneg (by positivity : 0 ≤ 2*q^2)]
  apply (div_le_iff₀ hden₀).2
  nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*q^2 by positivity)]

theorem two_changed_tilt_factors_error (x y q : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |oneChangedTiltFactor x q*oneChangedTiltFactor y q-(1-2*q)| ≤
      2*(|x|+|y|)*|q|+4*q^2 := by
  let r := oneChangedTiltFactor x q
  let s := oneChangedTiltFactor y q
  have h : r*s-(1-2*q) = (r-(1-q))+(s-(1-q))+(r-1)*(s-1) := by ring
  change |r*s-(1-2*q)| ≤ _
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  have hprod : |(r-1)*(s-1)| ≤ 4*q^2 := by
    rw [abs_mul]
    refine (mul_le_mul (one_changed_tilt_factor_deviation x q hx)
      (one_changed_tilt_factor_deviation y q hy) (abs_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = 4*(|q|)^2 := by ring
      _ = _ := by rw [sq_abs]
  have h₁ : |r-(1-q)| ≤ 2*|x| * |q| := one_changed_tilt_factor_error x q hx
  have h₂ : |s-(1-q)| ≤ 2*|y| * |q| := one_changed_tilt_factor_error y q hy
  nlinarith only [h₁,h₂,hprod]

/-- The weighted marked-slot exchange error, before any concentration
or normalization of the density ratio. -/
theorem tilt_factor_exchange_average {Ω : Type*} [Fintype Ω] (w old new selected outside : Ω → ℝ)
    (q scale : ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x*old x = 1)
    (he : ∀ x, |new x-old x*(1-q*(selected x+outside x))| ≤
      old x*scale*(selected x+outside x)) :
    |(∑ x, w x*new x)-
      (1-q*((∑ x, w x*old x*selected x)+(∑ x, w x*old x*outside x)))| ≤
      scale*((∑ x, w x*old x*selected x)+(∑ x, w x*old x*outside x)) := by
  have hsum : (∑ x, w x*(old x*(1-q*(selected x+outside x)))) =
      1-q*((∑ x, w x*old x*selected x)+(∑ x, w x*old x*outside x)) := by
    have h (x : Ω) : w x*(old x*(1-q*(selected x+outside x))) =
        w x*old x-q*(w x*old x*selected x+w x*old x*outside x) := by ring
    simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hn]
  rw [← hsum,← Finset.sum_sub_distrib]
  have hprod (x : Ω) : |w x*new x-w x*(old x*(1-q*(selected x+outside x)))| ≤
      scale*(w x*old x*selected x+w x*old x*outside x) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw x)]
    exact (mul_le_mul_of_nonneg_left (he x) (hw x)).trans_eq (by ring)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hprod x).trans_eq
    (by rw [← Finset.mul_sum,Finset.sum_add_distrib]))

end

end WindowMerge
