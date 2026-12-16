module

public import Mathlib.Tactic

@[expose] public section


/-! A packed signed polynomial can be checked for strict coefficient
positivity by subtracting a repunit and testing one bit per digit. -/
namespace EK.Large.Pack4.Digit
set_option exponentiation.threshold 1100
set_option maxRecDepth 5000

def pack (L : List ℤ) := L.foldr (fun x acc => x + 2^1024 * acc) 0
def R (n : ℕ) := ((2:ℕ)^(1024*n)-1)/(2^1024-1)

private def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+2^1024*ones n

private theorem ones_spec (n : ℕ) :
    ones n * (2^1024-1) + 1 = 2^(1024*n) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.mul_succ, pow_add, ← ih]
    generalize hb : (2:ℕ)^1024 = B
    have h : 0 < B := by rw [← hb]; positivity
    obtain ⟨C,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem ones_eq (n : ℕ) : R n = ones n := by
  unfold R
  rw [← ones_spec, Nat.add_sub_cancel]
  exact Nat.div_eq_of_eq_mul_left (by decide +kernel) rfl

private theorem mask_step {m n : ℕ}
    (h : m &&& (ones (n+1)*2^1023) = 0) :
    m % 2^1024 < 2^1023 ∧ m / 2^1024 &&& (ones n*2^1023) = 0 := by
  rw [ones, add_mul, one_mul, mul_assoc (2^1024) (ones n)] at h
  have hp : 0 < (2:ℕ)^1024 := by positivity
  have hlt : (2:ℕ)^1023 < 2^1024 := by decide +kernel
  constructor
  · have ht := congrArg (fun v : ℕ => v % 2^1024) h
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.zero_mod] at ht
    have hh := congrArg (fun v : ℕ => v.testBit 1023) ht
    simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.and_true,
      Nat.zero_testBit] at hh
    by_contra! hn
    have he : m % 2^1024 / 2^1023 = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hn
      · rw [show (1+1)*2^1023 = (2:ℕ)^1024 by decide +kernel]
        exact Nat.mod_lt _ hp
    rw [Nat.testBit_eq_decide_div_mod_eq, he] at hh
    contradiction
  · have ht := congrArg (fun v : ℕ => v / 2^1024) h
    simpa only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt,
      Nat.zero_add, Nat.zero_div] using ht

private theorem aux (L : List ℤ) (hbound : ∀ x ∈ L, |x| < 2^1022)
    (m : ℕ) (heq : pack L = (ones L.length : ℤ) + m)
    (hmask : m &&& (ones L.length * 2^1023) = 0) : ∀ x ∈ L, 0 < x := by
  induction L generalizing m with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,htail⟩ := List.forall_mem_cons.mp hbound
    obtain ⟨hlow,hhi⟩ := mask_step (n := L.length) hmask
    have hd := Nat.mod_add_div m (2^1024)
    change x + 2^1024 * pack L = ↑(ones (L.length+1)) + (m : ℤ) at heq
    rw [ones] at heq
    push_cast at heq
    rw [abs_lt] at hx
    have ht : pack L = (ones L.length : ℤ) + ↑(m/2^1024 : ℕ) := by omega
    exact List.forall_mem_cons.mpr ⟨by omega, ih htail _ ht hhi⟩

theorem sound {n : ℕ} (L : List ℤ) (hlen : L.length = n)
    (hbound : ∀ x ∈ L, |x| < 2^1022) (hz : (R n : ℤ) ≤ pack L)
    (hmask : ((pack L).toNat - R n) &&& (R n * 2^1023) = 0) :
    ∀ x ∈ L, 0 < x := by
  apply aux L hbound ((pack L).toNat - R n)
  · rw [hlen, ← ones_eq]
    omega
  · rwa [hlen, ← ones_eq]

end EK.Large.Pack4.Digit
