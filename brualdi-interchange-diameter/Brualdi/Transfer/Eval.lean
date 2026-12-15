module

public import Brualdi.Transfer.Triangle
public import Brualdi.Transfer.Circ

@[expose] public section

namespace BipartiteFeedback

open Finset

/-- Only the wrap-around entries of A lie strictly below the diagonal.
In row i these form an initial segment of length i − (n − d). -/
private theorem circA_below {n d : ℕ} (hd : d ≤ n) :
    below (circA n d) = ∑ i ∈ range n, (i - (n - d)) := by
  unfold below
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have h (x : Fin n) :
      (if x.val < i.val then (circA n d i x).toNat else 0) =
      if x.val < i.val - (n-d) then 1 else 0 := by
    by_cases hxi : x.val < i.val
    · simp only [circA, ite_eq_left hxi, ite_eq_right (not_le.mpr hxi)]
      by_cases hlt : n + x.val - i.val < d
      · simp [hlt, show x.val < i.val - (n-d) by omega]
      · simp [hlt, show ¬ x.val < i.val - (n-d) by omega]
    · simp [hxi, show ¬ x.val < i.val - (n-d) by omega]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < i.val - (n-d) then 1 else 0),
    ← sum_filter]
  have he : (range n).filter (fun x => x < i.val - (n-d)) = range (i.val - (n-d)) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  simp [he]

/-- The d positions directly preceding the diagonal in row i of B
contribute precisely those indexed by [i − d, i). -/
private theorem circB_below (n d : ℕ) :
    below (circB n d) = ∑ i ∈ range n, min i d := by
  unfold below
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have h (x : Fin n) :
      (if x.val < i.val then (circB n d i x).toNat else 0) =
      if i.val - d ≤ x.val ∧ x.val < i.val then 1 else 0 := by
    by_cases hxi : x.val < i.val
    · by_cases hlt : i.val - 1 - x.val < d
      · simp [circB, hxi, hlt, show i.val - d ≤ x.val by omega]
      · simp [circB, hxi, hlt, show ¬ i.val - d ≤ x.val by omega]
    · simp [hxi]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun x => if i.val - d ≤ x ∧ x < i.val then 1 else 0),
    ← sum_filter]
  have he : (range n).filter (fun x => i.val - d ≤ x ∧ x < i.val) =
      Ico (i.val - d) i.val := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  omega

/-- The below-diagonal count increases by exactly d(n−d). Both sums
contain the same staircase, and the remaining rows of B contribute d each. -/
theorem circ_gain {n d : ℕ} (hd : 2*d ≤ n) :
    below (circA n d) + d*(n-d) = below (circB n d) := by
  rw [circA_below (show d ≤ n by omega), circB_below]
  have hA : (∑ i ∈ range n, (i - (n-d))) = ∑ i ∈ range d, i := by
    have hz : (∑ i ∈ range (n-d), (i - (n-d))) = 0 :=
      sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    conv_lhs => arg 1; rw [show n = n-d+d by omega]
    rw [sum_range_add, hz, zero_add]
    simp
  have hB : (∑ i ∈ range n, min i d) = (∑ i ∈ range d, i) + (n-d)*d := by
    conv_lhs => arg 1; rw [show n = d+(n-d) by omega]
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun i hi => min_eq_left (mem_range.mp hi).le
    · simp
  rw [hA, hB, Nat.mul_comm d]

end BipartiteFeedback
