module

public import Joined.HiddenFieldCoordinates
public import Joined.HiddenLevelDecomposition

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- Conditional drift of the hidden part upon deleting a uniformly
selected label, averaging over the reextensions of the smaller set. -/
noncomputable def hiddenPartDeletionDrift {n : ℕ} (mode : HiddenFieldMode) (d : ℕ)
    (g : Row n → ℝ) (X : Row n) : ℝ :=
  let F (Y : Row n) := Last.Lev.realExpect (hiddenPartRows mode d Y) g
  Last.Lev.realExpect X (fun x =>
    Last.Lev.realExpect (X.erase x)ᶜ (fun y => F (insert y (X.erase x)))-F X)

private theorem hidden_part_rows_mem_slice {n d : ℕ} (mode : HiddenFieldMode) (X Y : Row n)
    (h : Y ∈ hiddenPartRows mode d X) : Y ∈ slice n d := by
  cases mode <;> simp only [hiddenPartRows,mem_filter] at h <;> exact h.1

/-- A summable bound on the deletion drift of each hidden degree yields
the drift bound for an arbitrary test on that hidden slice. -/
theorem hidden_part_deletion_norm_from_levels {n k d : ℕ}
    (mode : HiddenFieldMode) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hDegree : ∀ j ≤ d, ∀ (g : Row n → ℝ), Last.Level (univ : Row n) d j g →
      Real.sqrt (ms (univ : Row n) k (hiddenPartDeletionDrift mode d g)) ≤
        A j*Real.sqrt (ms (univ : Row n) d g))
    (g : Row n → ℝ) :
    Real.sqrt (ms (univ : Row n) k (hiddenPartDeletionDrift mode d g)) ≤
      (∑ j ∈ range (d+1), A j)*Real.sqrt (ms (univ : Row n) d g) := by
  obtain ⟨G,hLevel,hRec,hEnergy⟩ := slice_levels_with_energy (k := d) g
  let J := range (d+1)
  have hField (Y : Row n) : (𝔼 A ∈ hiddenPartRows mode d Y, g A) =
      ∑ j ∈ J, 𝔼 A ∈ hiddenPartRows mode d Y, G j A := by
    rw [expect_congr rfl (fun A hA => hRec A (hidden_part_rows_mem_slice mode Y A hA)),expect_sum_comm]
  have hDrift (X : Row n) : hiddenPartDeletionDrift mode d g X =
      ∑ j ∈ J, hiddenPartDeletionDrift mode d (G j) X := by
    simp only [hiddenPartDeletionDrift,hField,expect_sum_comm,← sum_sub_distrib]
  rw [ms_apply,expect_congr rfl (fun X _ => congrArg (fun x : ℝ => x^2) (hDrift X))]
  have hSum := sqrt_expect_square_sum ((univ : Row n).powersetCard k) J
    (fun j => hiddenPartDeletionDrift mode d (G j))
  refine hSum.trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [← ms_apply]
  exact (hDegree j (by have := mem_range.mp hj; omega) _ (hLevel j)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEnergy j (mem_range.mp hj))) (hA j))

end WindowRanks
