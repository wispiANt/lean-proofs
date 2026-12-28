module

public import Chord.PackedPlainSign

@[expose] public section

/-! The regularly spaced high bits form a geometric series. -/

namespace Chord.Packing

def geometricDigitMask (b n : ℕ) : ℕ :=
  ((1 <<< (b+(b+1)*n))-(1 <<< b))/((1 <<< (b+1))-1)

private theorem fastDigitMask_mul (b n : ℕ) :
    fastDigitMask b n*(2^(b+1)-1)+2^b = 2^(b+(b+1)*n) := by
  induction n with
  | zero => simp [fastDigitMask]
  | succ n ih =>
    have hlt : 2^b < (2 : ℕ)^(b+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hLow : (1 <<< b) < (2 : ℕ)^(b+1) := by simpa only [Nat.shiftLeft_eq,one_mul] using hlt
    have hpos : 0 < (2 : ℕ)^(b+1) := by positivity
    have hReg : 2^b*(2^(b+1)-1)+2^b = 2^b*2^(b+1) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    rw [fastDigitMask,← Nat.shiftLeft_add_eq_or_of_lt hLow]
    simp only [Nat.shiftLeft_eq,one_mul]
    calc
      _ = (fastDigitMask b n*(2^(b+1)-1))*2^(b+1)
          +(2^b*(2^(b+1)-1)+2^b) := by ring
      _ = 2^(b+(b+1)*n)*2^(b+1) := by rw [hReg,← Nat.add_mul,ih]
      _ = _ := by rw [← pow_add,Nat.mul_succ,Nat.add_assoc]

theorem geometricDigitMask_eq (b n : ℕ) : geometricDigitMask b n = fastDigitMask b n := by
  unfold geometricDigitMask
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [← fastDigitMask_mul,Nat.add_sub_cancel]
  apply Nat.mul_div_cancel
  have ht : 1 < (2 : ℕ)^(b+1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero b)
  omega

namespace PackedRationalRectangle

end PackedRationalRectangle

end Chord.Packing
