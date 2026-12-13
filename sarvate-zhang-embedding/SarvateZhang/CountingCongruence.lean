module

public import SarvateZhang.Counting

@[expose] public section

namespace SarvateZhang

private theorem choose_linear (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  rw [twice_choose]
  cases a with
  | zero => rfl
  | succ a =>
    change (a + 1) * a + (a + 1) = (a + 1) * (a + 1)
    ring

private theorem choose_mod_three_of_residue {a : ℕ} (ha : a % 3 = 0 ∨ a % 3 = 1) :
    a.choose 2 % 3 = 0 := by
  have h := congrArg (fun t : ℕ => t % 3) (choose_linear a)
  change (2 * a.choose 2 + a) % 3 = (a * a) % 3 at h
  rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod a a] at h
  rcases ha with ha | ha <;> rw [ha] at h <;> omega

private theorem choose_group_split (m n s : ℕ) :
    (m * n + s).choose 2 = n * n * m.choose 2 + m * (n.choose 2 + n * s) + s.choose 2 := by
  have htot := choose_linear (m * n + s)
  have hm := congrArg (fun t => n * n * t) (choose_linear m)
  have hn := congrArg (fun t => m * t) (choose_linear n)
  have hs := choose_linear s
  zify at htot hm hn hs ⊢
  have he :
      2 * ((m * n + s).choose 2 : ℤ) =
        2 * ((n : ℤ) * n * m.choose 2 + m * (n.choose 2 + n * s) + s.choose 2) := by
    linear_combination htot - hm - hn - hs
  omega

/-- The necessary counting test also guarantees that the residual new-pair
budget is a multiple of three. -/
theorem countingPred_residual_congr {m n lam s : ℕ} (h : OpenClass m n lam)
    (hp : CountingPred m n lam s) :
    (m * countingGroupPairs n lam s) % 3 = (lam * s.choose 2) % 3 := by
  have hm := h.2.1
  have ha := hp.2.1
  have cm := choose_mod_three_of_residue (a := m) (by omega)
  have ca := choose_mod_three_of_residue (a := m * n + s) (by omega)
  have hz := choose_group_split m n s
  have hzero : (n * n * m.choose 2) % 3 = 0 := by
    rw [Nat.mul_mod, cm, mul_zero]
    rfl
  rw [hz, Nat.add_mod, Nat.add_mod (n * n * m.choose 2), hzero, zero_add] at ca
  have hgroup : (lam * (n.choose 2 + n * s) + countingGroupPairs n lam s) % 3 = 0 := by
    unfold countingGroupPairs
    generalize max (s / 2) ((lam * n * (s - (n - 1)) + 1) / 2) = base
    change (lam * (n.choose 2 + n * s) +
      (base + (3 - (lam * (n.choose 2 + n * s) + base) % 3) % 3)) % 3 = 0
    omega
  have mul_zero_mod (a b : ℕ) (hb : b % 3 = 0) : (a * b) % 3 = 0 := by
    rw [Nat.mul_mod, hb, mul_zero]
    rfl
  have hplus : (m * (n.choose 2 + n * s) + s.choose 2) % 3 = 0 := by omega
  have hm1 := mul_zero_mod lam _ hplus
  have hm2 := mul_zero_mod m _ hgroup
  rw [Nat.mul_add, show lam * (m * (n.choose 2 + n * s)) =
    m * (lam * (n.choose 2 + n * s)) by ring, Nat.add_mod] at hm1
  rw [Nat.mul_add, Nat.add_mod] at hm2
  omega

/-- The rounded half-size budget, expressed in terms of the two residues
which determine the shape of an allocation. -/
theorem countingGroupPairs_residue {n lam s : ℕ} (hn : n % 6 = 5) (hs : s ≤ n - 1) :
    countingGroupPairs n lam s =
      s / 2 + (3 - ((lam % 3) * ((1 + 2 * (s % 3)) % 3) + s / 2 % 3) % 3) % 3 := by
  have hc := congrArg (fun t : ℕ => t % 3) (choose_linear n)
  change (2 * n.choose 2 + n) % 3 = (n * n) % 3 at hc
  have hn3 : n % 3 = 2 := by omega
  rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod n n, hn3] at hc
  have hc3 : n.choose 2 % 3 = 1 := by omega
  have hold : (n.choose 2 + n * s) % 3 = (1 + 2 * (s % 3)) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hc3, hn3]
    omega
  have hround : (lam * (n.choose 2 + n * s) + s / 2) % 3 =
      ((lam % 3) * ((1 + 2 * (s % 3)) % 3) + s / 2 % 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hold]
    omega
  simp only [countingGroupPairs, Nat.sub_eq_zero_of_le hs, mul_zero, zero_add,
    Nat.reduceDiv, Nat.max_eq_left (Nat.zero_le (s / 2)), hround]

#print axioms countingPred_residual_congr
#print axioms countingGroupPairs_residue

end SarvateZhang
