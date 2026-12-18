module
public import Krivine.MixDefs

@[expose] public section

namespace Krivine.Mix
open Finset

lemma rise_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ rise a n := by
  unfold rise
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

lemma rise_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rise a n := by
  unfold rise
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

lemma rise_add (a : ℝ) (n m : ℕ) :
    rise a (n+m) = rise a n * rise (a+n) m :=
  ascPochhammer_add_eval a n m

theorem mass_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (N i : ℕ) :
    0 ≤ mass x N i :=
  div_nonneg (mul_nonneg (by positivity) (mul_nonneg
    (rise_nonneg (div_nonneg hx.1 (by norm_num)) _)
    (rise_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (by norm_num)) _)))
    (rise_nonneg (by norm_num) _)

theorem normalized (x : ℝ) (N : ℕ) : ∑ i ∈ range (N+1), mass x N i = 1 := by
  unfold mass rise
  rw [← Finset.sum_div, Probe.normalize, div_self]
  exact (rise_pos (a := 1/2) (by norm_num) N).ne'

lemma choose_desc (N i k : ℕ) :
    N.choose (k+i) * (k+i).descFactorial k =
      N.descFactorial k * (N-k).choose i := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, Nat.choose_mul (Nat.le_add_right k i), Nat.add_sub_cancel_left, mul_assoc]

lemma numerator (x : ℝ) (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ range (N+1), ((N.choose i : ℝ) *
      (rise (x/2) i * rise ((1-x)/2) (N-i))) * i.descFactorial k =
      N.descFactorial k * rise (x/2) k * rise ((1/2)+k) (N-k) := by
  rw [show N+1 = k + (N-k+1) by omega, sum_range_add,
    sum_eq_zero (s := range k) (by
      intro i hi
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi)]
      simp), zero_add]
  have hv :
      rise ((1/2)+k) (N-k) =
       ∑ i ∈ range (N-k+1), ((N-k).choose i : ℝ) *
        (rise (x/2+k) i * rise ((1-x)/2) (N-k-i)) := by
    unfold rise
    rw [← ascPochhammer_eval_add_sum_range, show x/2 + (k:ℝ) + (1-x)/2 = 1/2 + k by ring]
  rw [hv, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (N.choose (k+i) : ℝ) * (k+i).descFactorial k =
      N.descFactorial k * ((N-k).choose i : ℝ) := by exact_mod_cast choose_desc N i k
  rw [rise_add, ← Nat.sub_sub, mul_right_comm, h]
  ring

theorem factorial_moment (x : ℝ) (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ range (N+1), mass x N i * i.descFactorial k =
      N.descFactorial k * limitMoment x k := by
  unfold mass limitMoment
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, numerator x N k hk,
    show rise (1/2) N = rise (1/2) k * rise (1/2+k) (N-k) by
      rw [← rise_add, Nat.add_sub_of_le hk]]
  have hb := rise_pos (a := 1/2+k) (by positivity) (N-k)
  rw [mul_div_mul_right _ _ hb.ne', mul_div_assoc]

theorem mean (x : ℝ) {N : ℕ} (hN : 0 < N) : moment x 1 N = x := by
  unfold moment
  simp_rw [pow_one, ← mul_div_assoc]
  have h := factorial_moment x N 1 hN
  simp only [Nat.descFactorial_one, limitMoment, rise, ascPochhammer_one, Polynomial.eval_X] at h
  rw [← Finset.sum_div, h]
  field_simp

end Krivine.Mix
