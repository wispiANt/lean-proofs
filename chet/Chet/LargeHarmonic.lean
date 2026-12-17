module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace Chet.Large
open Finset
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def harmonic (n : ℕ) : R := ∑ j ∈ range n, 1/((j:R)+1)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem harmonic_step (n : ℕ) :
    harmonic (n+1) = harmonic n + 1/((n:R)+1) := by
  unfold harmonic
  rw [sum_range_succ]

theorem harmonic_diff (n i : ℕ) (h : n ≤ i) :
    ((n:R)+1)*(harmonic i-harmonic n) ≤ i-(n:R) := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have t : (n:R) ≤ i := by exact_mod_cast hi
    have a := mul_le_mul_of_nonneg_right t (show (0:R) ≤ 1/((i:R)+1) by positivity)
    rw [harmonic_step,Nat.cast_add_one]
    have d : ((i:R)+1)*(1/((i:R)+1)) = 1 := by
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    linarith only [a,d,ih]

set_option maxHeartbeats 600000
theorem harmonic_est (m : ℕ) (hm : 128 ≤ m) :
    (harmonic (m-1):R) ≤ 6+((m:R)-128)/128 := by
  have e : (harmonic 0:R) = 0 := by simp [harmonic]
  have r := harmonic_diff (R:=R) 127 (m-1) (by omega)
  rw [Nat.cast_sub (by omega)] at r
  have t0 := harmonic_diff (R:=R) 0 1 (by decide)
  have t1 := harmonic_diff (R:=R) 1 2 (by decide)
  have t2 := harmonic_diff (R:=R) 2 3 (by decide)
  have t3 := harmonic_diff (R:=R) 3 5 (by decide)
  have t5 := harmonic_diff (R:=R) 5 7 (by decide)
  have t7 := harmonic_diff (R:=R) 7 11 (by decide)
  have t11 := harmonic_diff (R:=R) 11 15 (by decide)
  have t15 := harmonic_diff (R:=R) 15 23 (by decide)
  have t23 := harmonic_diff (R:=R) 23 31 (by decide)
  have t31 := harmonic_diff (R:=R) 31 47 (by decide)
  have t47 := harmonic_diff (R:=R) 47 63 (by decide)
  have t63 := harmonic_diff (R:=R) 63 95 (by decide)
  have t95 := harmonic_diff (R:=R) 95 127 (by decide)
  norm_num at *
  linarith
