module
public import Fusible.RunWords
public import Fusible.LemmaEH

@[expose] public section

/-!
# Condition C below 13/8 

Limits below `13/8` are `1`, `Y_j = 3/2 - 2^-j` (`j ≥ 2`) and `X_t = 13/8 - 2^-t` (`t ≥ 4`), each the
run limit of the preceding limit (`condC_runLimit`, `condC_one`), and `3/2 = X_3`, a limit of limits.
At `3/2`, condition C fails for every `n`: `h(3/2) = 4`, and `Y = 3/2 - 2H = 3/2 - 2^-(n+3)` is the limit
`Y_(n+3)` with `h(Y) = n + 4` (Lemma H), so its gap is `H/2`, not `H`. RUN-low at `x = 3/2` therefore needs
the reference-chain argument, not `runLow_closed`.
-/

namespace FusibleNumber.RangeC

open FusibleNumber FusibleNumber.GapA2 FusibleNumber.RunWords

theorem hmax_three_halves : hmax (3 / 2 : ℚ) = 4 := by
  have h := lemmaH_pow 1
  norm_num at h
  exact h

/-- Condition C fails at the limit of limits `x = 3/2`, for every interval index `n`. -/
theorem not_condC_three_halves (n : ℕ) : ¬ CondC (3 / 2) n := by
  rintro ⟨hY, hh⟩
  rw [hmax_three_halves] at hY hh
  have hrep : 2 - (3 / 2 - 2 / 2 ^ (4 + n) : ℚ) = ((2 ^ (n + 2) + 1 : ℕ) : ℚ) / 2 ^ (n + 3) := by
    push_cast
    rw [show 4 + n = (n + 3) + 1 by ring, show n + 3 = (n + 2) + 1 by ring, pow_succ, pow_succ]
    field_simp
    ring
  have hodd : (2 ^ (n + 2) + 1) % 2 = 1 := by
    rw [pow_succ]; omega
  have h3 : 3 ≤ 2 ^ (n + 2) + 1 := by
    have : 2 ^ 2 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hH := lemmaH hY (n + 3) _ hodd h3 hrep
  have hpc : pc (2 ^ (n + 2) + 1) = 2 := by
    have := pc_two_pow_add (n + 2) 0 0 (by omega) (by norm_num)
    simpa [pc_zero] using this
  have hlog : Nat.log 2 (2 ^ (n + 2) + 1) = n + 2 :=
    log_eq _ _ (by omega) (by have := @Nat.one_le_two_pow (n + 2); omega)
  rw [hpc, hlog] at hH
  omega

end FusibleNumber.RangeC
