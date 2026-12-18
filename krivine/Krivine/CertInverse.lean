module
public import Krivine.CertSixteen
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Krivine.Cert
open PowerSeries Finset
noncomputable section

def actual (c : PowerSeries ℝ) (n r : ℕ) : ℝ :=
  ((r+1+2*n).factorial : ℝ) * coeff (r+1+2*n) (c^(r+1)) / (r+1).factorial

theorem actual_first (c : PowerSeries ℝ) (n : ℕ) :
    actual c n 0 = ((2*n+1).factorial : ℝ) * coeff (2*n+1) c := by
  simp [actual, add_comm 1]

theorem actual_zero {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c) (r : ℕ) :
    actual c 0 r = 1 := by
  have h := (low hc).1
  obtain ⟨d, hd⟩ := X_dvd_iff.mpr hc.1
  rw [hd, ← pow_one (X : PowerSeries ℝ), coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self] at h
  rw [coeff_zero_eq_constantCoeff_apply] at h
  simp only [actual, hd, mul_pow, mul_zero, add_zero, coeff_X_pow_mul',
    ite_eq_left (le_refl _), Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, h,
    one_pow, mul_one]
  exact div_self (by positivity)

theorem pairs (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), g i = ∑ j ∈ range n, (g (2*j) + g (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

theorem convolution {c : PowerSeries ℝ} (hc : constantCoeff c = 0)
    (he : ∀ i, coeff (2*i) c = 0) (r n : ℕ) :
    coeff (r+1+2*n) (derivative c * c^(r+1)) =
      ∑ j ∈ range (n+1), coeff (2*j+1) c * ((2*j : ℕ)+1 : ℝ) *
          coeff (r+1+2*(n-j)) (c^(r+1)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let g := fun i => coeff i (derivative c) * coeff (r+1+2*n-i) (c^(r+1))
  trans ∑ i ∈ range (2*(n+1)), g i
  · symm
    refine sum_subset (range_mono (by omega : 2*(n+1) ≤ r+1+2*n+1)) ?_
    intro i hi hlo
    rw [mem_range] at hi
    rw [mem_range] at hlo
    have hlt : r+1+2*n-i < r+1 := by omega
    have hz : coeff (r+1+2*n-i) (c^(r+1)) = 0 := by
      apply coeff_of_lt_order
      exact (Nat.cast_lt.mpr hlt).trans_le (le_order_pow_of_constantCoeff_eq_zero _ hc)
    exact mul_eq_zero_of_right _ hz
  rw [pairs]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  dsimp [g]
  rw [coeff_derivative, coeff_derivative, show 2*j+1+1 = 2*(j+1) by omega,
    he, zero_mul, zero_mul, add_zero, show r+1+2*n-2*j = r+1+2*(n-j) by omega]

theorem actual_deriv (c : PowerSeries ℝ) (r n : ℕ) :
    actual c n (r+1) =
      ((r+1+2*n).factorial : ℝ) * coeff (r+1+2*n) (derivative c * c^(r+1)) /
        (r+1).factorial := by
  have h := congrArg (coeff (r+1+2*n)) (derivative.leibniz_pow c (r+1+1))
  rw [coeff_derivative, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm (c^_)] at h
  rw [actual, show r+1+1+2*n = r+1+2*n+1 by omega, Nat.factorial_succ (r+1),
    Nat.factorial_succ (r+1+2*n), Nat.cast_mul, Nat.cast_mul, Nat.cast_add (r+1+2*n) 1,
    Nat.cast_one]
  rw [show ((↑(r+1+2*n) : ℝ)+1) * ↑(r+1+2*n).factorial *
       coeff (r+1+2*n+1) (c^(r+1+1)) =
       ↑(r+1+2*n).factorial * (coeff (r+1+2*n+1) (c^(r+1+1)) * (↑(r+1+2*n)+1)) by ring,
       h]
  field_simp [Nat.factorial_ne_zero]

theorem actual_succ {c : PowerSeries ℝ} (hc : constantCoeff c = 0)
    (he : ∀ i, coeff (2*i) c = 0) (r n : ℕ) :
    actual c n (r+1) =
      ∑ j ∈ range (n+1), ((r+1+2*n).choose (2*j) : ℝ) * actual c j 0 * actual c (n-j) r := by
  rw [actual_deriv, convolution hc he, mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Nat.cast_choose ℝ (by omega : 2*j ≤ r+1+2*n), actual_first, actual,
    show r+1+2*n-2*j = r+1+2*(n-j) by omega, Nat.factorial_succ (2*j),
    Nat.cast_mul (2*j+1) (2*j).factorial, Nat.cast_add (2*j) 1, Nat.cast_one]
  field_simp [Nat.factorial_ne_zero]

end
end Krivine.Cert
