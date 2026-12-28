module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem abs_exp_sub_one_bound (x : ℝ) :
    |Real.exp x-1| ≤ |x| *Real.exp |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using Real.exp_le_exp.mpr hx)]
    have h := Real.add_one_le_exp (-x)
    have hb := mul_le_mul_of_nonneg_right h (Real.exp_nonneg x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, one_mul, neg_mul] at hb
    linarith only [hb]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', abs_of_nonpos (sub_nonpos.mpr (by simpa using Real.exp_le_exp.mpr hx')),
      neg_sub]
    have h := Real.add_one_le_exp x
    have hb : 1 ≤ Real.exp (-x) := by simpa using (Real.exp_le_exp.mpr (neg_nonneg.mpr hx'))
    have hc := mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hx')
    linarith only [h, hc]

private theorem real_pow_le_factorial_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x^n ≤ (n.factorial:ℝ)*Real.exp x := by
  have h : HasSum (fun j : ℕ => x^j/(j.factorial:ℝ)) (Real.exp x) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hterm : x^n/(n.factorial:ℝ) ≤ Real.exp x := by
    rw [← h.tsum_eq]
    exact h.summable.le_tsum n (fun j _ => by positivity)
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp hterm).trans_eq (by ring)

/-- If both signed exponential moments are controlled at the indicated rate,
then the exponential of the centered error has a controlled relative error
in every integer moment. The scale is the inverse of the spare rate. -/
theorem finite_exponential_relative_error {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (k : ℕ) (rate H : ℝ) (hrate : 0 < rate) (hw : ∀ x, 0 ≤ w x)
    (h₁ : ∑ x, w x*Real.exp ((rate+k)*X x) ≤ H)
    (h₂ : ∑ x, w x*Real.exp ((rate+k)*(-X x)) ≤ H) :
    ∑ x, w x*|Real.exp (X x)-1|^k ≤
      2*(k.factorial:ℝ)*rate⁻¹^k*H := by
  have hh (x : Ω) : |Real.exp (X x)-1|^k ≤
      (k.factorial:ℝ)*rate⁻¹^k*Real.exp ((rate+k)*|X x|) := by
    have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_sub_one_bound (X x)) k
    have ht := real_pow_le_factorial_exp (rate*|X x|) (by positivity) k
    have ht' : |X x|^k ≤ (k.factorial:ℝ)*rate⁻¹^k*Real.exp (rate*|X x|) := by
      have hr := mul_le_mul_of_nonneg_left ht (pow_nonneg (inv_nonneg.mpr hrate.le) k)
      rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hrate.ne', one_mul] at hr
      exact hr.trans_eq (by ring)
    rw [mul_pow] at habs
    refine habs.trans ((mul_le_mul_of_nonneg_right ht' (pow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_)
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hab (x : Ω) : Real.exp ((rate+k)*|X x|) ≤
      Real.exp ((rate+k)*X x)+Real.exp ((rate+k)*(-X x)) := by
    by_cases hx : 0 ≤ X x
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos (le_of_not_ge hx)]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((hh x).trans (mul_le_mul_of_nonneg_left (hab x) (by positivity))) (hw x)).trans ?_
  simp_rw [mul_left_comm (w _) ((k.factorial:ℝ)*rate⁻¹^k), ← Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)).trans_eq (by ring)

end
end WindowMerge
