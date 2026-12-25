module

public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section
namespace BrualdiShen.Parameters

set_option exponentiation.threshold 100000

def alphabet (r : ℕ) : ℕ := Nat.findGreatest (fun d => d^96100 ≤ r) r
def size (r : ℕ) : ℕ := r / (alphabet r)^96000
def degree (r : ℕ) : ℕ := 1 + 96000 * (alphabet r - 1)
def scale (r : ℕ) : ℕ := size r * degree r

variable {r c d : ℕ}

theorem le_alphabet (h : d^96100 ≤ r) : d ≤ alphabet r :=
  Nat.le_findGreatest (P := fun x => x^96100 ≤ r)
    ((Nat.le_self_pow (by decide) d).trans h) h

theorem lower (r : ℕ) : alphabet r ^ 96100 ≤ r := by
  apply Nat.findGreatest_spec (P := fun x => x^96100 ≤ r) (Nat.zero_le r)
  rw [zero_pow (by decide : 96100 ≠ 0)]
  exact Nat.zero_le _

theorem upper (r : ℕ) : r < (alphabet r + 1)^96100 :=
  lt_of_not_ge (fun h => (Nat.lt_succ_self _).not_ge (le_alphabet h))

theorem alphabet_pos (hr : 0 < r) : 0 < alphabet r :=
  le_alphabet (d := 1) (by rw [one_pow]; exact hr)

theorem size_lower (hr : 0 < r) : alphabet r ^ 100 ≤ size r := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (alphabet_pos hr))).mpr
  rw [← pow_add]
  exact lower r

theorem size_upper (hr : 0 < r) : size r < 2^96100 * alphabet r ^ 100 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (alphabet_pos hr))).mpr
  rw [mul_assoc, ← pow_add, ← mul_pow]
  exact (upper r).trans_le (Nat.pow_le_pow_left (by have := alphabet_pos hr; omega) _)

theorem scale_upper (hr : 0 < r) :
    scale r ≤ (2^96100 * 96001) * alphabet r ^ 101 := by
  have hd : degree r ≤ 96001 * alphabet r := by
    unfold degree
    have := alphabet_pos hr
    omega
  refine (Nat.mul_le_mul (size_upper hr).le hd).trans_eq ?_
  rw [mul_mul_mul_comm, pow_succ (alphabet r) 100]

/-- The same threshold works for every admissible column count. -/
theorem scale_budget (C : ℕ) (hr : 0 < r)
    (hlarge : ((C * (2^96100 * 96001)^90)^10)^96100 ≤ r)
    (hc : r ≤ c^10) : C * scale r ^ 90 ≤ c := by
  have h := le_alphabet hlarge
  have hp : (C * scale r ^ 90)^10 ≤ c^10 := by
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (scale_upper hr) 90)) 10) ?_
    rw [mul_pow (2^96100 * 96001) _ 90, ← pow_mul, ← mul_assoc, mul_pow, ← pow_mul]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (alphabet_pos hr) (by decide : 101 * 90 * 10 + 1 ≤ 96100)).trans
      ((lower r).trans hc)
  exact le_of_not_gt (fun hlt => hp.not_gt (Nat.pow_lt_pow_left hlt (by decide)))

end BrualdiShen.Parameters
