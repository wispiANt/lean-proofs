module

public import Chord.Packing
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Build the packed sign mask by shifting and adjoining a low bit,
without exponentiation at each selected position. -/

namespace Chord.Packing

def fastDigitMask (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ((fastDigitMask b n) <<< (b+1)) ||| (1 <<< b)

theorem fastDigitMask_covers (b n i : ℕ) (hi : i < n) :
    (fastDigitMask b n).testBit (b+i*(b+1)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [fastDigitMask,Nat.testBit_lor]
    rcases i with _ | i
    · simp
    · have he : b+(i+1)*(b+1) = b+1+(b+i*(b+1)) := by ring
      rw [he,Nat.testBit_shiftLeft]
      have h : ¬ b+1+(b+i*(b+1)) < b+1 := by omega
      have h' : b+1+(b+i*(b+1))-(b+1) = b+i*(b+1) := by omega
      simp [h,h',ih i (by omega)]

end Chord.Packing
