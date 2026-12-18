module
public import ExactEKR.Count
public import ExactEKR.Ratio
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ExactEKR
open Finset Nat

theorem scaled_count {n k r t s : ℕ} (hk : k ≤ n) (hd : t+r*s ≤ k)
    (hs : s ≤ n-k) (hr : 1 ≤ r) :
    (B n k r t s).card * (n-t).descFactorial (r*s) =
      star n k t * weight (n-k) (k-t) t (r*s) s := by
  rw [count_B hk (hd.trans hk) hs, weight, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have hi' := h.trans (Nat.le_mul_of_pos_left s hr)
  have eq := trace_ratio hi' (h.trans hs) (show r*s-i ≤ k-t by omega)
  rw [show n-k+(k-t) = n-t by omega, show n-t-r*s = n-(t+r*s) by omega] at eq
  rw [Nat.mul_assoc, eq, star]
  ac_rfl

theorem scales_positive : 0 < descFactorial 1022 6 ∧ 0 < descFactorial 1022 12 :=
  ⟨descFactorial_pos.mpr (by decide), descFactorial_pos.mpr (by decide)⟩

theorem large_first : (B 1026 853 6 4 1).card < star 1026 853 4 := by
  have pos : 0 < star 1026 853 4 := choose_pos (by decide)
  apply Nat.lt_of_mul_lt_mul_right (a := descFactorial (1026-4) (6*1))
  rw [scaled_count (by decide) (by decide) (by decide) (by decide)]
  exact Nat.mul_lt_mul_of_pos_left first_weight pos

theorem large_second : star 1026 853 4 < (B 1026 853 6 4 2).card := by
  have pos : 0 < star 1026 853 4 := choose_pos (by decide)
  apply Nat.lt_of_mul_lt_mul_right (a := descFactorial (1026-4) (6*2))
  rw [scaled_count (by decide) (by decide) (by decide) (by decide)]
  exact Nat.mul_lt_mul_of_pos_left second_weight pos

theorem real_test :
    threshold (853/1026) 6 = 1806590205470581/451590872919493 := by
  norm_num [threshold]

end ExactEKR
