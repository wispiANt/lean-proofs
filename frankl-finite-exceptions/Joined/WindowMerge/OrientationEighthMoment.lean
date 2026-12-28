module

public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.OrientationExponential

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem eighth_le_two_exp (r x : ℝ) (hr : 0 < r) :
    x^8 ≤ 40320*r^8*(Real.exp (x/r)+Real.exp ((-x)/r)) := by
  have h := Real.pow_div_factorial_le_exp |x/r| (abs_nonneg (x/r)) 8
  have hfactorial : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfactorial, div_le_iff₀ (by norm_num : (0 : ℝ) < 40320)] at h
  have he : Real.exp |x/r| ≤ Real.exp (x/r)+Real.exp ((-x)/r) := by
    rcases le_total 0 (x/r) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hneg, neg_div]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hpow : |x/r|^8*r^8 = x^8 := by
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul |x/r|, sq_abs, ← pow_mul, div_pow]
    field_simp
  rw [← hpow]
  have hh := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right he
    (by norm_num : (0 : ℝ) ≤ 40320))) (pow_nonneg hr.le 8)
  nlinarith only [hh]

/-- The terminal value of a sum of independent one-mark compensators has
an eighth-moment bound at the variance plus maximal-jump scale. -/
theorem independent_orientation_eighth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (g : ι → ℝ) (r : ℝ) (hr : 0 < r) (hg : ∀ i, |g i| ≤ r)
    (hv : (∑ i, p i*(1-p i)*(g i)^2) ≤ r^2) :
    (∑ b : ι → Bool, (∏ i, if b i then p i else 1-p i) *
      (∑ i, g i*((if b i then 1 else 0)-p i))^8) ≤ 80640*Real.exp 1*r^8 := by
  let w (b : ι → Bool) := ∏ i, if b i then p i else 1-p i
  let X (b : ι → Bool) := ∑ i, g i*((if b i then 1 else 0)-p i)
  let J (c : ℝ) := ∑ b, w b * Real.exp (c*X b)
  have hw (b : ι → Bool) : 0 ≤ w b := by
    apply Finset.prod_nonneg
    intro i _
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2
  have hexp (c : ℝ) (hc : |c| = 1/r) : J c ≤ Real.exp 1 := by
    have hsmall (i : ι) : |c*g i| ≤ 1 := by
      rw [abs_mul, hc, one_div, inv_mul_eq_div]
      exact (div_le_iff₀ hr).2 (by simpa using hg i)
    have h := independent_orientation_exp p hp g c hsmall
    unfold J X
    simp only [Finset.mul_sum, ← mul_assoc]
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have he : (∑ i, p i*(1-p i)*(c*g i)^2) = c^2*(∑ i, p i*(1-p i)*(g i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    have hc' : c^2 = 1/r^2 := by rw [← sq_abs c, hc, div_pow, one_pow]
    rw [hc']
    have hpos : 0 < r^2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1/r^2 by positivity)
    refine hh.trans_eq ?_
    field_simp
  have hplus := hexp (1/r) (abs_of_nonneg (by positivity))
  have hminus := hexp (-(1/r)) ((abs_neg _).trans (abs_of_nonneg (by positivity)))
  change (∑ b, w b*(X b)^8) ≤ _
  calc
    _ ≤ ∑ b, w b*(40320*r^8*(Real.exp ((1/r)*X b)+Real.exp ((-(1/r))*X b))) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b)
      simpa only [div_eq_mul_inv, one_mul, neg_mul, mul_comm (r⁻¹)] using eighth_le_two_exp r (X b) hr
    _ = (40320*r^8)*(J (1/r)+J (-(1/r))) := by
      dsimp only [J]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_add]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hplus hminus)
        (show 0 ≤ 40320*r^8 by positivity)
      linarith only [h]

end
end WindowMerge
