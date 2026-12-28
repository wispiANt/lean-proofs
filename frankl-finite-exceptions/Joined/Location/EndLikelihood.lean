module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Location

/-- Count two disjoint subsets by choosing the rank items first or the prescribed
zeros first. This identity handles zero rank weights without division. -/
theorem end_choose_zeros (B k i : ℕ) :
    B.choose k * (B - k).choose i = B.choose i * (B - i).choose k := by
  have hk : k ≤ k + i := Nat.le_add_right k i
  have hi : i ≤ k + i := Nat.le_add_left i k
  calc
    _ = B.choose (k + i) * (k + i).choose k := by
      simpa using (Nat.choose_mul (n := B) hk).symm
    _ = B.choose (k + i) * (k + i).choose i := by
      rw [← Nat.choose_symm hi, Nat.add_sub_cancel]
    _ = _ := by simpa using Nat.choose_mul (n := B) hi

/-- Reweighting of the left end from the number of zeros in the end and in the
whole population. The factor on the right is the law with the zero positions
prescribed. The division-free identity includes vanishing ranks with k > B - i. -/
theorem left_end_likelihood_cross_mul (L B d k i : ℕ) :
    (B.choose k * (L - B).choose (d - k)) *
        ((B - k).choose i * L.choose i) * (L - i).choose d =
      ((B - i).choose k * (L - B).choose (d - k)) *
        (B.choose i * (L - d).choose i) * L.choose d := by
  have hcell := end_choose_zeros B k i
  have hpop := end_choose_zeros L d i
  calc
    _ = (B.choose k * (B - k).choose i) *
        (L.choose i * (L - i).choose d) * (L - B).choose (d - k) := by ring
    _ = _ := by rw [hcell, ← hpop]; ring

/-- The right-end ratio compares the observed feasible rank counts in the
larger population with those after deleting the extra end positions. Counts
above the shorter end length are handled by the separate surplus mass. -/
theorem right_end_likelihood_cross_mul (L B d k i : ℕ) :
    (B.choose k * (L - B).choose (d - k)) *
        ((B + i).choose i * (L + i - d).choose i) * (L + i).choose d =
      ((B + i).choose k * (L - B).choose (d - k)) *
        ((B + i - k).choose i * (L + i).choose i) * L.choose d := by
  have hcell := end_choose_zeros (B + i) k i
  have hpop := end_choose_zeros (L + i) d i
  rw [Nat.add_sub_cancel] at hcell hpop
  calc
    _ = ((B + i).choose i * B.choose k) *
        ((L + i).choose d * (L + i - d).choose i) * (L - B).choose (d - k) := by ring
    _ = _ := by rw [← hcell, hpop]; ring

/-- Successive rank ratios of the likelihoods in §19.8. Written without
division, the identity also holds at the last feasible offset. -/
theorem end_likelihood_successive (A B k : ℕ) :
    A.choose (k + 1) * B.choose k * (B - k) =
      A.choose k * B.choose (k + 1) * (A - k) := by
  apply Nat.eq_of_mul_eq_mul_right (m := k + 1) (by omega)
  calc
    _ = (A.choose (k + 1) * (k + 1)) * (B.choose k * (B - k)) := by ring
    _ = (A.choose k * (A - k)) * (B.choose (k + 1) * (k + 1)) := by
      rw [Nat.choose_succ_right_eq A k, Nat.choose_succ_right_eq B k]
    _ = _ := by ring

end Location
