module

public import ChanPak.GadgetStep
public import ChanPak.QuotientBasic

@[expose] public section


/-! Realizing rational ratios with exact Euclidean quotient cost, including integer ratios. -/
namespace ChanPak
open Step

def unitMark : Marked := ⟨Unit, (), fun _ _ => le_rfl⟩

theorem unitMark_size : size unitMark = 1 := Fintype.card_unit

theorem unitMark_ratio : ratio unitMark = 1 := by
  have h : count unitMark = 1 := Order.linearExtensionCount_of_subsingleton Unit
  have : Subsingleton unitMark.carrier := inferInstanceAs (Subsingleton Unit)
  have g : deleted unitMark = 1 := Order.linearExtensionCount_of_subsingleton (Rest unitMark)
  simp [ratio, h, g]

theorem add_integer (P : Marked) (k : ℕ) :
    ∃ Q : Marked, size Q = size P + k ∧ ratio Q = k + ratio P := by
  induction k with
  | zero => exact ⟨P,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨Q,hq,hr⟩ := ih
    exact ⟨keep Q,by rw [size_keep,hq]; omega,by rw [ratio_keep,hr,Nat.cast_succ]; ring⟩

theorem realize (N b : ℕ) (hb : 0 < b) (h : b ≤ N) :
    ∃ P : Marked, size P = quotientSum N b ∧ ratio P = (N : ℚ) / b := by
  have hdiv : 0 < N / b := Nat.div_pos h hb
  have hcast : ((N / b - 1 : ℕ) : ℚ) = (N / b : ℕ) - (1 : ℚ) := by
    rw [Nat.cast_sub hdiv,Nat.cast_one]
  have heq : (N : ℚ) / b = ((N / b : ℕ) : ℚ) + (N % b : ℕ) / (b : ℚ) := by
    have hc : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hk : (N : ℚ) = ((N / b : ℕ) : ℚ) * b + (N % b : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N b).symm
    rw [hk, add_div, mul_div_cancel_right₀ _ hc]
  rw [quotientSum_step N b hb, heq]
  by_cases hr : N % b = 0
  · obtain ⟨Q,hq,hQ⟩ := add_integer unitMark (N / b - 1)
    refine ⟨Q, ?_, ?_⟩
    · rw [hq, unitMark_size, hr, quotientSum_zero]; omega
    · rw [hQ, hcast, unitMark_ratio, hr, Nat.cast_zero, zero_div]; ring
  · have hlt := Nat.mod_lt N hb
    obtain ⟨P,hp,hP⟩ := realize b (N % b) (Nat.pos_of_ne_zero hr) hlt.le
    obtain ⟨Q,hq,hQ⟩ := add_integer (switch P) (N / b - 1)
    refine ⟨Q, ?_, ?_⟩
    · rw [hq, size_switch, hp]; omega
    · rw [hQ, hcast, ratio_switch, hP, inv_div]; ring
termination_by b

end ChanPak
