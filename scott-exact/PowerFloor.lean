module

public import Exact
public import Mathlib.Data.Nat.Cast.Order.Field

@[expose] public section

/-! Lower bounds for large powers by repeated squaring.
The rounding denominator is fixed, so it never grows with the exponent. -/
namespace TwoColours.Reduced.Fr

def roundDown (x : Fr) (scale : ℕ) : Fr :=
  if h : 0 < scale then ⟨x.num * scale / x.den, scale, h⟩ else nat 0

theorem roundDown_le (x : Fr) (scale : ℕ) : (x.roundDown scale).val ≤ x.val := by
  unfold roundDown
  split
  · rw [← vle]
    exact (le_iff _ _).mpr (Nat.div_mul_le_self (x.num * scale) x.den)
  · simpa using x.nn

/-- Base-16 digits of the exponent, most significant first. The state is
the numerator of a lower bound over 2^s. A step costs one small power and one
shift instead of eight rounded products. External kernels divide long
numbers slowly, so the scale is a power of two and there is no division. The
Nat functions are named directly so kernels find their accelerated operations. -/
def digits (X s : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => Nat.pow 2 s) (fun _ ih n => cond (Nat.ble 16 n)
    (Nat.shiftRight (Nat.mul (Nat.pow (ih (Nat.shiftRight n 4)) 16) (Nat.pow X (Nat.land n 15)))
      (Nat.mul s (Nat.add 15 (Nat.land n 15))))
    (Nat.shiftRight (Nat.mul (Nat.pow 2 s) (Nat.pow X n)) (Nat.mul s n))) k

theorem digits_le (X s k : ℕ) : ∀ n, n < 16^k →
    (digits X s k n : ℝ)/(2^s:ℕ) ≤ ((X:ℝ)/(2^s:ℕ))^n := by
  have hS : (0:ℝ) < (2^s:ℕ) := by positivity
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    change (((2:ℕ)^s:ℕ):ℝ)/(2^s:ℕ) ≤ _
    rw [div_self hS.ne',pow_zero]
  | succ k ih =>
    intro n hn
    change ((cond (Nat.ble 16 n) (((digits X s k (n >>> 4))^16*X^(n &&& 15)) >>> (s*(15+(n &&& 15))))
      ((2^s*X^n) >>> (s*n)) : ℕ):ℝ)/_ ≤ _
    rw [show n &&& 15 = n%16 from Nat.and_two_pow_sub_one_eq_mod n 4,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      pow_mul,pow_mul]
    generalize hq : (2^s:ℕ) = S at *
    cases Nat.ble 16 n with
    | false =>
      simp only [Bool.cond_false]
      refine (div_le_div_of_nonneg_right Nat.cast_div_le hS.le).trans_eq ?_
      push_cast
      rw [div_pow]
      field_simp
    | true =>
      simp only [Bool.cond_true]
      have h := ih (n/16) (Nat.div_lt_of_lt_mul (by rwa [pow_succ,mul_comm] at hn))
      refine (div_le_div_of_nonneg_right Nat.cast_div_le hS.le).trans ?_
      have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 16)
        (show (0:ℝ) ≤ ((X:ℝ)/S)^(n%16) by positivity)
      rw [← pow_mul,← pow_add,mul_comm (n/16) 16,Nat.div_add_mod] at h'
      refine le_trans (le_of_eq ?_) h'
      push_cast
      rw [div_pow,div_pow,div_div,pow_add]
      have : (S:ℝ)^16 = S^15*S := by rw [← pow_succ]
      rw [this]
      field_simp

/-- Lower power with scale rounded down to a power of two. -/
def powFloor (x : Fr) (n scale : ℕ) : Fr :=
  ⟨digits (Nat.div (Nat.shiftLeft x.num (Nat.log2 scale)) x.den) (Nat.log2 scale)
    (Nat.succ (Nat.shiftRight (Nat.log2 n) 2)) n, Nat.pow 2 (Nat.log2 scale),
    Nat.pow_pos (by decide)⟩

theorem powFloor_le (x : Fr) (n scale : ℕ) :
    (x.powFloor n scale).val ≤ x.val ^ n := by
  have hn : n < 16^(Nat.succ (Nat.shiftRight (Nat.log2 n) 2)) := by
    have h : n < 2^(n.log2+1) := Nat.lt_log2_self
    refine h.trans_le ?_
    rw [show 16 = 2^4 by rfl,← pow_mul,show Nat.shiftRight n.log2 2 = n.log2/4 from
      Nat.shiftRight_eq_div_pow _ _]
    exact Nat.pow_le_pow_right (by decide)
      (show n.log2+1 ≤ 4*(n.log2/4+1) by omega)
  refine (digits_le _ _ _ n hn).trans (pow_le_pow_left₀ (by positivity) ?_ n)
  have h := roundDown_le x (2^(Nat.log2 scale))
  unfold roundDown at h
  rw [dite_eq_left (by positivity)] at h
  rwa [← Nat.shiftLeft_eq] at h

/-- A near-one base raised to a large exponent. -/
theorem floor_pilot :
    (nat 271828).val / (nat 100000).val ≤
    (((nat 1000001).div (nat 1000000)).val ^ 1000000) := by
  apply le_trans _ (powFloor_le _ _ (2^80))
  rw [← vdiv,← vle]
  decide +kernel

end TwoColours.Reduced.Fr
