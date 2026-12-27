module

public import CrossBiased.Wallis
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Finset
namespace CrossBiased

private lemma lower_pow (x : ℝ) (i : ℕ) :
    (i:ℝ)*x^(i-1)*x = i*x^i := by
  cases i with
  | zero => simp
  | succ i => simp only [Nat.add_sub_cancel,pow_succ, mul_assoc]

theorem bin_derivative {m i : ℕ} (hi : i ≤ m) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (fun y => bin m y i)
      (i*bin m x i/x - (↑i+1)*bin m x (i+1)/x) x := by
  have e := bin_step x hi
  have d := (((hasDerivAt_id' x).pow i).mul
    (((hasDerivAt_id' x).const_sub 1).pow (m-i))).const_mul (m.choose i : ℝ)
  simp only [Pi.pow_apply, Nat.cast_sub hi] at d
  convert d using 1
  · funext y
    simp [bin, atom, mul_assoc]
  have hp := sub_pos.mpr hx'
  apply mul_right_cancel₀ hp.ne'
  rw [← sub_div,div_mul_eq_mul_div, div_eq_iff hx.ne']
  have a := lower_pow x i
  have b := lower_pow (1-x) (m-i)
  rw [Nat.cast_sub hi] at b
  unfold bin atom at *
  linear_combination -e - (m.choose i : ℝ)*(1-x)^(m-i)*(1-x)*a +
    (m.choose i : ℝ)*x^i*x*b

theorem tail_derivative {m k : ℕ} (hk : k ≤ m) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasDerivAt (fun y => tail m y k) (k*bin m x k/x) x := by
  let g := fun i : ℕ => (max k i : ℕ) * bin m x (max k i) / x
  have h : ∀ i ∈ range (m+1), HasDerivAt
      (fun y => if k ≤ i then bin m y i else 0) (g i - g (i+1)) x := by
    intro i hi
    by_cases e : k ≤ i
    · simp only [g,max_eq_right e,max_eq_right (show k ≤ i+1 by omega),if_pos e,
        Nat.cast_add,Nat.cast_one]
      exact bin_derivative (Nat.le_of_lt_succ (mem_range.mp hi)) hx hx'
    · simp only [g,max_eq_left (le_of_not_ge e),max_eq_left (show i+1 ≤ k by omega),
        if_neg e,sub_self]
      exact hasDerivAt_const x 0
  have d := HasDerivAt.fun_sum (A := fun i y => if k ≤ i then bin m y i else 0) h
  rw [sum_range_sub'] at d
  simpa [g,max_eq_right (show k ≤ m+1 by omega),bin,tail] using d

theorem tail_slope {m k : ℕ} (hk : k ≤ m) {p q : ℝ} (hp : 0 < p) (hq : q < 1)
    (hpq : p < q) : ∃ x ∈ Set.Ioo p q,
      tail m q k - tail m p k = (q-p)*(k*bin m x k/x) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (fun y => tail m y k)
    (fun y => k*bin m y k/y) hpq
    (fun y hy => (tail_derivative hk (hp.trans_le hy.1) (hy.2.trans_lt hq)).continuousAt.continuousWithinAt)
    (fun y hy => tail_derivative hk (hp.trans hy.1) (hy.2.trans hq))
  exact ⟨x,hx,by rw [e,mul_div_cancel₀ _ (sub_pos.mpr hpq).ne']⟩
end CrossBiased
