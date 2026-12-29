module

public import Myers.Reduction

@[expose] public section

/-! Supporting lines for balanced block sizes.
We first support one binomial, then sum over the two block sizes. -/
namespace Myers

theorem choose_contact (q k : ℕ) :
    q * q.choose k = q.choose (k+1) + k * (q+1).choose (k+1) := by
  have h := Nat.add_one_mul_choose_eq q k
  rw [add_mul, one_mul, mul_add, mul_one, mul_comm _ k, Nat.choose_succ_succ'] at h
  rw [Nat.choose_succ_succ']
  omega

theorem choose_support (x q k : ℕ) :
    x * q.choose k ≤ x.choose (k+1) + k * (q+1).choose (k+1) := by
  rcases le_total q x with h | h
  · induction x, h using Nat.le_induction with
    | base => exact (choose_contact q k).le
    | succ x hx ih =>
      rw [Nat.succ_mul, Nat.choose_succ_succ']
      have := Nat.choose_le_choose k hx
      omega
  · induction h using Nat.decreasingInduction with
    | self => exact (choose_contact q k).le
    | of_succ x hx ih =>
      rw [Nat.succ_mul, Nat.choose_succ_succ'] at ih
      have := Nat.choose_le_choose k (Nat.le_of_succ_le hx)
      omega

theorem F_support (k n q : ℕ) (hk : 0 < k) :
    n * q.choose k ≤ F k n + k^2 * (q+1).choose (k+1) := by
  let a := k - n % k
  let b := n % k
  let u := n / k
  have hab : a + b = k := Nat.sub_add_cancel (Nat.mod_lt n hk).le
  have he : a*u + b*(u+1) = n := by
    rw [mul_add, mul_one, ← add_assoc, ← add_mul, hab]
    exact Nat.div_add_mod n k
  calc
    _ = a * (u * q.choose k) + b * ((u+1) * q.choose k) := by
      rw [← mul_assoc, ← mul_assoc b, ← add_mul, he]
    _ ≤ _ := by
      have h := add_le_add (Nat.mul_le_mul_left a (choose_support u q k))
        (Nat.mul_le_mul_left b (choose_support (u+1) q k))
      refine h.trans_eq ?_
      change _ = a * u.choose (k+1) + b * (u+1).choose (k+1) + _
      rw [mul_add a, mul_add b, add_add_add_comm, ← add_mul, hab, sq, mul_assoc k]

theorem F_contact (k n : ℕ) (hk : 0 < k) :
    n * (n/k).choose k = F k n + k^2 * (n/k+1).choose (k+1) := by
  have hm := (Nat.mod_lt n hk).le
  calc
    _ = (k * (n/k) + n%k) * (n/k).choose k := by rw [Nat.div_add_mod]
    _ = _ := by
      rw [add_mul, mul_assoc, choose_contact, F, Nat.choose_succ_succ', mul_add k,
        Nat.sub_mul, sq, mul_assoc k k, mul_add (n%k)]
      have := Nat.mul_le_mul_right ((n/k).choose (k+1)) hm
      omega

theorem F_zero {k n : ℕ} (h : n < k^2) : F k n = 0 := by
  have hk : 0 < k := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h
  have hq := (Nat.div_lt_iff_lt_mul hk).2 (show n < k*k by rwa [← sq])
  simp [F, Nat.choose_eq_zero_of_lt (show n/k < k+1 by omega),
    Nat.choose_eq_zero_of_lt (show n/k+1 < k+1 by omega)]

theorem lower_iff_lines (k n m : ℕ) (hk : 0 < k) :
    F k n ≤ m ↔ ∀ h, n * R k h ≤ m + k^2 * w (k+2) h := by
  simp only [R, w_choose]
  constructor
  · intro hm h
    exact (F_support k n (h+k) hk).trans (by rw [← add_assoc]; gcongr)
  · intro h
    by_cases hn : n < k^2
    · simp [F_zero hn]
    have hq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).2 (by rwa [← sq, ← not_lt])
    specialize h (n/k-k)
    rw [← add_assoc, Nat.sub_add_cancel hq, F_contact k n hk] at h
    exact Nat.le_of_add_le_add_right h

end Myers
