module

public import BK.Counting

@[expose] public section

namespace BK

/-- The only exponential estimate. All powers are natural numbers. -/
lemma decay (t : ℕ) (h : 157 ≤ t) : (64*t)*(64*t)*7^t < 8^t := by
  induction t, h using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have step : (64*(k+1))*(64*(k+1))*7 ≤ 8*((64*k)*(64*k)) := by
      have eq : 8*((64*k)*(64*k)) + 4096*(14*k+7) =
          (64*(k+1))*(64*(k+1))*7 + 4096*(k*k) := by ring
      have := Nat.mul_le_mul_right k hk
      omega
    calc
      _ = (64*(k+1))*(64*(k+1))*7 * 7^k := by rw [pow_succ]; ring
      _ ≤ 8*((64*k)*(64*k))*7^k := Nat.mul_le_mul_right _ step
      _ = 8*((64*k)*(64*k)*7^k) := by ring
      _ < 8*8^k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [pow_succ,mul_comm]

theorem cutoff {n : ℕ} (h : 10000 ≤ n) : RangeOK n ((n+63)/64) := by
  let t := (n+63)/64
  have a : n ≤ 64*t := by unfold t; omega
  refine ⟨by omega,by omega,?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)) (decay t (by omega))
