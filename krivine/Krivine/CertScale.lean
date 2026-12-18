module
public import Krivine.Odd

@[expose] public section

namespace Krivine.Cert
open PowerSeries
open Finset (range sum_range_succ' sum_congr mul_sum)
open Expr
noncomputable section

theorem scaled_product (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    (∏ j ∈ range i, (x + 2*(j:ℝ))*(y + 2*(j:ℝ))) =
      (x*y)^i * val (1/x-1) (1/y-1) (P i) := by
  have hc : (∏ _j ∈ range i, x*y) = (x*y)^i := by simp
  rw [val_P, ← hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  field_simp
  ring

theorem rescaled_f (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (i : ℕ) :
    coeff (2*i+1) (f x y) =
      (x*y)^i * val (1/x-1) (1/y-1) (P i) / (2*i+1).factorial := by
  rw [f, coeff_mk, ite_eq_left (by omega), show (2*i+1)/2 = i by omega, scaled_product x y hx hy]

theorem actual_sum {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (hx : 0 < x) (hy : 0 < y) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range (n+1), (x*y)^i * val (1/x-1) (1/y-1) (P i) *
      actual c (n-i) (2*i) = 0 := by
  have h := truncate hc (2*n+1)
  rw [show 2*n+1+1 = 2*(n+1) by omega, pairs, coeff_X, ite_eq_right (by omega)] at h
  rw [← mul_zero ((2*n+1).factorial : ℝ), ← h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have he : coeff (2*i) (f x y) = 0 := by rw [f, coeff_mk, ite_eq_right (by omega)]
  rw [he, zero_mul, zero_add, actual, rescaled_f x y hx hy, show 2*i+1+2*(n-i) = 2*n+1 by omega]
  ring

theorem scaled_A {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (hx : 0 < x) (hy : 0 < y) (n r : ℕ) :
    actual c n r = (x*y)^n * val (1/x-1) (1/y-1) (A n r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    cases n with
    | zero => rw [actual_zero hc, val_A_zero, pow_zero, one_mul]
    | succ m =>
      have first_row : actual c (m+1) 0 =
          (x*y)^(m+1) * val (1/x-1) (1/y-1) (A (m+1) 0) := by
        have h := actual_sum hc hx hy (m+1) (by omega)
        rw [sum_range_succ', pow_zero, P, val, Nat.cast_one, mul_one, one_mul,
          Nat.sub_zero, mul_zero] at h
        rw [eq_neg_of_add_eq_zero_right h, val_A_first, mul_neg, mul_sum]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [Nat.add_sub_add_right, ih (m-i) (by omega)]
        have he : (x*y)^(m+1) = (x*y)^(i+1) * (x*y)^(m-i) := by
          rw [← pow_add, show i+1+(m-i) = m+1 by omega]
        rw [he]
        ring
      induction r with
      | zero => exact first_row
      | succ r ihr =>
        rw [actual_succ hc.1 (even_zero hc), val_A_succ, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have h0 : actual c i 0 = (x*y)^i * val (1/x-1) (1/y-1) (A i 0) := by
          by_cases hi0 : i = m+1
          · subst i
            exact first_row
          · exact ih i (by omega) 0
        have h1 : actual c (m+1-i) r =
            (x*y)^(m+1-i) * val (1/x-1) (1/y-1) (A (m+1-i) r) := by
          by_cases hi0 : i = 0
          · simpa [hi0] using ihr
          · exact ih _ (by omega) _
        have he : (x*y)^(m+1) = (x*y)^i * (x*y)^(m+1-i) := by
          rw [← pow_add, show i+(m+1-i) = m+1 by omega]
        rw [h0, h1, he]
        ring
end
end Krivine.Cert
