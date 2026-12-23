module

public import InducedPlanar.Permutation

@[expose] public section

open Replay
namespace PlanarTuran

@[simp] theorem bit_at (a i : ℕ) : (bit a).testBit i = decide (a = i) := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem sum_disjoint {a b : ℕ} (h : ∀ i, a.testBit i → b.testBit i → False) :
    a+b = a ||| b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · simp [hb]
    have eq := ih (by omega) (a := a/2) (fun i => by
      simpa only [Nat.testBit_succ] using h (i+1))
    have hz := h 0
    simp only [Nat.testBit_zero,decide_eq_true_eq] at hz
    have lo : (a ||| b) % 2 = a%2 + b%2 := by
      rw [Nat.or_mod_two]
      rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with he|he <;> first | (rw [ha,he]; decide) | exact (hz ha he).elim
    have hi := Nat.or_div_two (a := a) (b := b)
    omega

theorem clearBits {a b : ℕ} (h : ∀ i, b.testBit i → a.testBit i) (j : ℕ) :
    (a-b).testBit j = (a.testBit j && !b.testBit j) := by
  have e : a = (a ^^^ b) + b := by
    rw [sum_disjoint]
    · apply Nat.eq_of_testBit_eq
      intro i
      specialize h i
      simp only [Nat.testBit_or,Nat.testBit_xor]
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
    · intro i
      simp only [Nat.testBit_xor]
      specialize h i
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  rw [show a-b = a ^^^ b by omega,Nat.testBit_xor]
  specialize h j
  clear e
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

private def copies : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^31 * copies k + 1

private theorem copies_bit {r : ℕ} (hr : r < 2^31) (k i j : ℕ) (hi : i < k) (hj : j < 31) :
    (r * copies k).testBit (31*i+j) = r.testBit j := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [copies,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm r,Nat.testBit_two_pow_mul_add _ hr]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [ite_eq_right (by omega),show 31*(i+1)+j-31 = 31*i+j by omega]
      exact ih i (by omega)

set_option exponentiation.threshold 650 in
theorem colBit {r v i j : ℕ} (hr : r < 2^31) (hv : v < 20) (hj : j < 32) :
    (deposit r <<< v).testBit (32*i+j) = (decide (j = v) && r.testBit i && decide (i < 20)) := by
  have shape (a b : ℕ) (hb : b < 32) :
      columnMask.testBit (32*a+b) = (decide (a < 20) && decide (b = 0)) := by
    by_cases ha : a < 20
    · simp [axis a b ha hb,ha]
    · have lt : columnMask < 2^640 := by decide +kernel
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [ha]
  rw [Nat.testBit_shiftLeft,deposit,Nat.testBit_and]
  rcases lt_trichotomy j v with h|rfl|h
  · by_cases hz : i = 0
    · subst i; simp [h.ne,show ¬j ≥ v by omega]
    rw [show 32*i+j-v = 32*(i-1)+(32+j-v) by omega,shape _ _ (by omega)]
    simp [h.ne,show 32+j-v ≠ 0 by omega]
  · rw [Nat.add_sub_cancel]
    by_cases hi : i < 20
    · have hm : columnMask.testBit (32*i) = true := by simpa [hi] using shape i 0 (by decide)
      rw [hm,show (bit 620-1)/(bit 31-1) = copies 20 by decide +kernel,
        show 32*i = 31*i+i by omega,copies_bit hr _ i i hi (by omega)]
      simp [hi]
    · have hm : columnMask.testBit (32*i) = false := by simpa [hi] using shape i 0 (by decide)
      simp [hm,hi]
  · rw [show 32*i+j-v = 32*i+(j-v) by omega,shape _ _ (by omega)]
    simp [show j ≠ v by omega,show j-v ≠ 0 by omega]

theorem rowBit {r v i j : ℕ} (hr : r < 2^32) (hj : j < 32) :
    (r <<< (32*v)).testBit (32*i+j) = (decide (i = v) && r.testBit j) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy i v with h|rfl|h
  · simp [h.ne,show ¬32*i+j ≥ 32*v by omega]
  · simp
  · rw [Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [h.ne']
end PlanarTuran
