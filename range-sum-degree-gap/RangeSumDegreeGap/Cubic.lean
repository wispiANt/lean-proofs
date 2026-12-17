module

public import RangeSumDegreeGap.Moments

@[expose] public section

/-!
# A cubic counterexample to the coefficient 2/3

For p = 3k + 2 the fibre counts of x ↦ x³ + x have reduced degree 2k.
This contradicts the conjecture following KMNS Problem 5.1 for k ≥ 3.
-/

noncomputable section
open Polynomial

namespace RangeGap

variable {p k : ℕ} [hp : Fact p.Prime]

private theorem power_sum_zero (i : ℕ) (hi : i < p - 1) :
    ∑ x : ZMod p, x ^ i = 0 :=
  FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rwa [ZMod.card])

private theorem power_sum_top : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have h (x : ZMod p) : x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [hx, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    · simp [hx, ZMod.pow_card_sub_one_eq_one hx]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]

private theorem sum_eval_zero (g : (ZMod p)[X]) (hg : g.natDegree < p - 1) :
    ∑ x, g.eval x = 0 := by
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [← Finset.mul_sum, power_sum_zero i (by omega), mul_zero]

private theorem sum_eval_top (g : (ZMod p)[X]) (hg : g.natDegree = p - 1) :
    ∑ x, g.eval x ≠ 0 := by
  have hp1 := hp.out.one_lt
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    ← Finset.mul_sum, coeff_natDegree, hg, power_sum_top]
  · exact mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega)))
      (neg_ne_zero.mpr one_ne_zero)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.mul_sum, power_sum_zero i (by omega), mul_zero]

/-- A fibre-count polynomial, with each summand an indicator function. -/
def fibrePoly (f : ZMod p → ZMod p) : (ZMod p)[X] :=
  ∑ x : ZMod p, (1 - (X - C (f x)) ^ (p - 1))

private theorem fibre_eval (f : ZMod p → ZMod p) (y : ZMod p) :
    (fibrePoly f).eval y = ∑ x, if f x = y then 1 else 0 := by
  rw [fibrePoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro x _
  rw [eval_sub, eval_one, eval_pow, eval_sub, eval_X, eval_C]
  by_cases hx : f x = y
  · simp [hx, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
  · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm hx)), ite_eq_right hx, sub_self]

private theorem fibre_moment (f : ZMod p → ZMod p) (j : ℕ) :
    ∑ y, (fibrePoly f).eval y * y ^ j = ∑ x, (f x) ^ j := by
  simp_rw [fibre_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem fibre_sum (f : ZMod p → ZMod p) (j : ℕ) (hne : ∑ x, (f x) ^ j ≠ 0) :
    ∑ y, ((fibrePoly f).eval y).val = p := by
  have hlt (y : ZMod p) : (Finset.univ.filter (fun x => f x = y)).card < p := by
    conv_rhs => rw [← ZMod.card p, ← Finset.card_univ]
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hall => hne ?_⟩
    have he (x : ZMod p) : f x = y := (Finset.mem_filter.mp (hall (Finset.mem_univ x))).2
    simp [he, ZMod.card]
  simp_rw [fibre_eval, Finset.sum_boole, ZMod.val_natCast_of_lt (hlt _), Finset.card_filter]
  rw [Finset.sum_comm]
  simp [ZMod.card]

/-- The first nonvanishing moment determines the degree. -/
private theorem fibre_degree (f : ZMod p → ZMod p) (r : ℕ) (hr : r ≤ p - 1)
    (hzero : ∀ j < r, ∑ x, (f x) ^ j = 0) (hne : ∑ x, (f x) ^ r ≠ 0) :
    (fibrePoly f).natDegree = p - 1 - r := by
  have he (j : ℕ) : ∑ y, eval y (fibrePoly f * X ^ j) = ∑ x, (f x) ^ j := by
    simpa only [eval_mul, eval_pow, eval_X] using fibre_moment f j
  have hdeg (j : ℕ) : (fibrePoly f * X ^ j).natDegree = (fibrePoly f).natDegree + j := by
    have hnon : fibrePoly f ≠ 0 := fun h => hne (by rw [← he r, h]; simp)
    rw [natDegree_mul hnon (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
  have hle : (fibrePoly f).natDegree ≤ p - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro x _
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one, natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  by_contra h
  rcases lt_or_gt_of_ne h with hsmall | hlarge
  · exact hne ((he r).symm.trans (sum_eval_zero _ (by rw [hdeg]; omega)))
  · let j := p - 1 - (fibrePoly f).natDegree
    have hj : j < r := by unfold j; omega
    exact sum_eval_top (fibrePoly f * X ^ j) (by rw [hdeg]; unfold j; omega)
      ((he j).trans (hzero j hj))

private theorem cubic_lower_moments (hpk : p = 3 * k + 2) (j : ℕ) (hj : j < k + 1) :
    ∑ x : ZMod p, (x ^ 3 + x) ^ j = 0 := by
  have h := sum_eval_zero ((X ^ 3 + X : (ZMod p)[X]) ^ j) (by
    rw [natDegree_pow, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    · omega
    · rw [natDegree_X, natDegree_X_pow]
      decide)
  simpa only [eval_pow, eval_add, eval_X] using h

/-- In (X³ + X)^(k+1) the only contributing exponent is 3k+1 = p-1.
The top exponent p+1 reduces to 2 on the field. -/
private theorem cubic_first_moment (hpk : p = 3 * k + 2) (hk : 3 ≤ k) :
    ∑ x : ZMod p, (x ^ 3 + x) ^ (k + 1) ≠ 0 := by
  simp_rw [add_pow, ← pow_mul, ← pow_add]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [← Finset.sum_mul, show 3 * k + (k + 1 - k) = p - 1 by omega, power_sum_top,
      Nat.choose_succ_self_right]
    refine mul_ne_zero (neg_ne_zero.mpr one_ne_zero) ?_
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_mul]
    rcases lt_or_gt_of_ne hne with hlo | hhi
    · rw [power_sum_zero _ (by omega), zero_mul]
    · rw [show 3 * i + (k + 1 - i) = p + 1 by omega]
      have h (x : ZMod p) : x ^ (p + 1) = x ^ 2 := by rw [pow_succ, ZMod.pow_card, sq]
      simp_rw [h]
      rw [power_sum_zero _ (by omega), zero_mul]

theorem cubic_profile (hpk : p = 3 * k + 2) (hk : 3 ≤ k) :
    let h := fibrePoly (fun x : ZMod p => x ^ 3 + x)
    (∑ y : ZMod p, (h.eval y).val) = p ∧ h.natDegree = 2 * k := by
  have hne := cubic_first_moment hpk hk
  exact ⟨fibre_sum _ (k + 1) hne,
    (fibre_degree _ (k + 1) (by omega) (cubic_lower_moments hpk) hne).trans (by omega)⟩

theorem cubic_counterexample (hpk : p = 3 * k + 2) (hk : 3 ≤ k) :
    ∃ h : (ZMod p)[X], (∑ a : ZMod p, (h.eval a).val) = p ∧ h.natDegree = 2 * k := by
  exact ⟨_, cubic_profile hpk hk⟩

end RangeGap
