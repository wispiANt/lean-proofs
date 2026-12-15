module

public import Fusible.MD

@[expose] public section

/-! # Fusion trees (machine-generated; each node checked by `fuse_lb`)

Lower bounds on `hmax` at the points the strip instances of Lemma SW use. -/

namespace FusibleNumber.TheoremC.HeightBridge.SW
open GapA2 Cell EnxLimit

theorem fus_two : IsFusible (2 : ℚ) ∧ 9 ≤ hmax (2 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (9/8 : ℚ) ∧ 3 ≤ hmax (9/8 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (9/8 : ℚ) = ((1/2 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n2.2; omega⟩
  have n4 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n5 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (23/16 : ℚ) ∧ 5 ≤ hmax (23/16 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (23/16 : ℚ) = ((15/16 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n5.2; omega⟩
  have n7 : IsFusible (27/16 : ℚ) ∧ 6 ≤ hmax (27/16 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (27/16 : ℚ) = ((15/16 : ℚ) + (23/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n6.2; omega⟩
  have n8 : IsFusible (29/16 : ℚ) ∧ 7 ≤ hmax (29/16 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (29/16 : ℚ) = ((15/16 : ℚ) + (27/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n7.2; omega⟩
  have n9 : IsFusible (15/8 : ℚ) ∧ 8 ≤ hmax (15/8 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/8 : ℚ) = ((15/16 : ℚ) + (29/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n8.2; omega⟩
  have n10 : IsFusible (2 : ℚ) ∧ 9 ≤ hmax (2 : ℚ) := by
    have f := Splits.fuse_lb n3.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (2 : ℚ) = ((9/8 : ℚ) + (15/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n3.2; have := n9.2; omega⟩
  exact n10

theorem fus_n9_8 : IsFusible (9/8 : ℚ) ∧ 3 ≤ hmax (9/8 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (9/8 : ℚ) ∧ 3 ≤ hmax (9/8 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (9/8 : ℚ) = ((1/2 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n2.2; omega⟩
  exact n3

theorem fus_n19_16 : IsFusible (19/16 : ℚ) ∧ 4 ≤ hmax (19/16 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (19/16 : ℚ) ∧ 4 ≤ hmax (19/16 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (19/16 : ℚ) = ((1/2 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n3.2; omega⟩
  exact n4

theorem fus_n33_16 : IsFusible (33/16 : ℚ) ∧ 11 ≤ hmax (33/16 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (19/16 : ℚ) ∧ 4 ≤ hmax (19/16 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (19/16 : ℚ) = ((1/2 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n3.2; omega⟩
  have n5 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n6 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (47/32 : ℚ) ∧ 6 ≤ hmax (47/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (47/32 : ℚ) = ((31/32 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n6.2; omega⟩
  have n8 : IsFusible (55/32 : ℚ) ∧ 7 ≤ hmax (55/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (55/32 : ℚ) = ((31/32 : ℚ) + (47/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n7.2; omega⟩
  have n9 : IsFusible (59/32 : ℚ) ∧ 8 ≤ hmax (59/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (59/32 : ℚ) = ((31/32 : ℚ) + (55/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n8.2; omega⟩
  have n10 : IsFusible (61/32 : ℚ) ∧ 9 ≤ hmax (61/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (61/32 : ℚ) = ((31/32 : ℚ) + (59/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n9.2; omega⟩
  have n11 : IsFusible (31/16 : ℚ) ∧ 10 ≤ hmax (31/16 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/16 : ℚ) = ((31/32 : ℚ) + (61/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n10.2; omega⟩
  have n12 : IsFusible (33/16 : ℚ) ∧ 11 ≤ hmax (33/16 : ℚ) := by
    have f := Splits.fuse_lb n4.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (33/16 : ℚ) = ((19/16 : ℚ) + (31/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n4.2; have := n11.2; omega⟩
  exact n12

theorem fus_n17_8 : IsFusible (17/8 : ℚ) ∧ 12 ≤ hmax (17/8 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (19/16 : ℚ) ∧ 4 ≤ hmax (19/16 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (19/16 : ℚ) = ((1/2 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n3.2; omega⟩
  have n5 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n6 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (47/32 : ℚ) ∧ 6 ≤ hmax (47/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (47/32 : ℚ) = ((31/32 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n6.2; omega⟩
  have n8 : IsFusible (55/32 : ℚ) ∧ 7 ≤ hmax (55/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (55/32 : ℚ) = ((31/32 : ℚ) + (47/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n7.2; omega⟩
  have n9 : IsFusible (59/32 : ℚ) ∧ 8 ≤ hmax (59/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (59/32 : ℚ) = ((31/32 : ℚ) + (55/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n8.2; omega⟩
  have n10 : IsFusible (61/32 : ℚ) ∧ 9 ≤ hmax (61/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (61/32 : ℚ) = ((31/32 : ℚ) + (59/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n9.2; omega⟩
  have n11 : IsFusible (31/16 : ℚ) ∧ 10 ≤ hmax (31/16 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/16 : ℚ) = ((31/32 : ℚ) + (61/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n10.2; omega⟩
  have n12 : IsFusible (33/16 : ℚ) ∧ 11 ≤ hmax (33/16 : ℚ) := by
    have f := Splits.fuse_lb n4.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (33/16 : ℚ) = ((19/16 : ℚ) + (31/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n4.2; have := n11.2; omega⟩
  have n13 : IsFusible (17/8 : ℚ) ∧ 12 ≤ hmax (17/8 : ℚ) := by
    have f := Splits.fuse_lb n4.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (17/8 : ℚ) = ((19/16 : ℚ) + (33/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n4.2; have := n12.2; omega⟩
  exact n13

theorem fus_n511_512 : IsFusible (511/512 : ℚ) ∧ 9 ≤ hmax (511/512 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n6.2; omega⟩
  have n8 : IsFusible (255/256 : ℚ) ∧ 8 ≤ hmax (255/256 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/256 : ℚ) = ((0 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n7.2; omega⟩
  have n9 : IsFusible (511/512 : ℚ) ∧ 9 ≤ hmax (511/512 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (511/512 : ℚ) = ((0 : ℚ) + (255/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n8.2; omega⟩
  exact n9

theorem fus_n65_32 : IsFusible (65/32 : ℚ) ∧ 11 ≤ hmax (65/32 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (9/8 : ℚ) ∧ 3 ≤ hmax (9/8 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (9/8 : ℚ) = ((1/2 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n2.2; omega⟩
  have n4 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n5 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (47/32 : ℚ) ∧ 6 ≤ hmax (47/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (47/32 : ℚ) = ((31/32 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n6.2; omega⟩
  have n8 : IsFusible (55/32 : ℚ) ∧ 7 ≤ hmax (55/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (55/32 : ℚ) = ((31/32 : ℚ) + (47/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n7.2; omega⟩
  have n9 : IsFusible (59/32 : ℚ) ∧ 8 ≤ hmax (59/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (59/32 : ℚ) = ((31/32 : ℚ) + (55/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n8.2; omega⟩
  have n10 : IsFusible (61/32 : ℚ) ∧ 9 ≤ hmax (61/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (61/32 : ℚ) = ((31/32 : ℚ) + (59/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n9.2; omega⟩
  have n11 : IsFusible (31/16 : ℚ) ∧ 10 ≤ hmax (31/16 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/16 : ℚ) = ((31/32 : ℚ) + (61/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n10.2; omega⟩
  have n12 : IsFusible (65/32 : ℚ) ∧ 11 ≤ hmax (65/32 : ℚ) := by
    have f := Splits.fuse_lb n3.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (65/32 : ℚ) = ((9/8 : ℚ) + (31/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n3.2; have := n11.2; omega⟩
  exact n12

theorem fus_n131_64 : IsFusible (131/64 : ℚ) ∧ 13 ≤ hmax (131/64 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (9/8 : ℚ) ∧ 3 ≤ hmax (9/8 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (9/8 : ℚ) = ((1/2 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n2.2; omega⟩
  have n4 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n5 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n6.2; omega⟩
  have n8 : IsFusible (95/64 : ℚ) ∧ 7 ≤ hmax (95/64 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (95/64 : ℚ) = ((63/64 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n7.2; omega⟩
  have n9 : IsFusible (111/64 : ℚ) ∧ 8 ≤ hmax (111/64 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (111/64 : ℚ) = ((63/64 : ℚ) + (95/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n8.2; omega⟩
  have n10 : IsFusible (119/64 : ℚ) ∧ 9 ≤ hmax (119/64 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (119/64 : ℚ) = ((63/64 : ℚ) + (111/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n9.2; omega⟩
  have n11 : IsFusible (123/64 : ℚ) ∧ 10 ≤ hmax (123/64 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (123/64 : ℚ) = ((63/64 : ℚ) + (119/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n10.2; omega⟩
  have n12 : IsFusible (125/64 : ℚ) ∧ 11 ≤ hmax (125/64 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (125/64 : ℚ) = ((63/64 : ℚ) + (123/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n11.2; omega⟩
  have n13 : IsFusible (63/32 : ℚ) ∧ 12 ≤ hmax (63/32 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/32 : ℚ) = ((63/64 : ℚ) + (125/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n12.2; omega⟩
  have n14 : IsFusible (131/64 : ℚ) ∧ 13 ≤ hmax (131/64 : ℚ) := by
    have f := Splits.fuse_lb n3.1 n13.1 (by rw [abs_lt]; constructor <;> norm_num) (show (131/64 : ℚ) = ((9/8 : ℚ) + (63/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n3.2; have := n13.2; omega⟩
  exact n14

theorem fus_n135_64 : IsFusible (135/64 : ℚ) ∧ 15 ≤ hmax (135/64 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (79/64 : ℚ) ∧ 6 ≤ hmax (79/64 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (79/64 : ℚ) = ((1/2 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n5.2; omega⟩
  have n7 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n8 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n7.2; omega⟩
  have n9 : IsFusible (191/128 : ℚ) ∧ 8 ≤ hmax (191/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (191/128 : ℚ) = ((127/128 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n8.2; omega⟩
  have n10 : IsFusible (223/128 : ℚ) ∧ 9 ≤ hmax (223/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (223/128 : ℚ) = ((127/128 : ℚ) + (191/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n9.2; omega⟩
  have n11 : IsFusible (239/128 : ℚ) ∧ 10 ≤ hmax (239/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (239/128 : ℚ) = ((127/128 : ℚ) + (223/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n10.2; omega⟩
  have n12 : IsFusible (247/128 : ℚ) ∧ 11 ≤ hmax (247/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (247/128 : ℚ) = ((127/128 : ℚ) + (239/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n11.2; omega⟩
  have n13 : IsFusible (251/128 : ℚ) ∧ 12 ≤ hmax (251/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (251/128 : ℚ) = ((127/128 : ℚ) + (247/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n12.2; omega⟩
  have n14 : IsFusible (253/128 : ℚ) ∧ 13 ≤ hmax (253/128 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n13.1 (by rw [abs_lt]; constructor <;> norm_num) (show (253/128 : ℚ) = ((127/128 : ℚ) + (251/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n13.2; omega⟩
  have n15 : IsFusible (127/64 : ℚ) ∧ 14 ≤ hmax (127/64 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n14.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/64 : ℚ) = ((127/128 : ℚ) + (253/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n14.2; omega⟩
  have n16 : IsFusible (135/64 : ℚ) ∧ 15 ≤ hmax (135/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n15.1 (by rw [abs_lt]; constructor <;> norm_num) (show (135/64 : ℚ) = ((79/64 : ℚ) + (127/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n15.2; omega⟩
  exact n16

theorem fus_n541_256 : IsFusible (541/256 : ℚ) ∧ 17 ≤ hmax (541/256 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (79/64 : ℚ) ∧ 6 ≤ hmax (79/64 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (79/64 : ℚ) = ((1/2 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n5.2; omega⟩
  have n7 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n8 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n7.2; omega⟩
  have n9 : IsFusible (255/256 : ℚ) ∧ 8 ≤ hmax (255/256 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/256 : ℚ) = ((0 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n8.2; omega⟩
  have n10 : IsFusible (383/256 : ℚ) ∧ 9 ≤ hmax (383/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (383/256 : ℚ) = ((255/256 : ℚ) + (255/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n9.2; omega⟩
  have n11 : IsFusible (447/256 : ℚ) ∧ 10 ≤ hmax (447/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (447/256 : ℚ) = ((255/256 : ℚ) + (383/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n10.2; omega⟩
  have n12 : IsFusible (479/256 : ℚ) ∧ 11 ≤ hmax (479/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (479/256 : ℚ) = ((255/256 : ℚ) + (447/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n11.2; omega⟩
  have n13 : IsFusible (495/256 : ℚ) ∧ 12 ≤ hmax (495/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (495/256 : ℚ) = ((255/256 : ℚ) + (479/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n12.2; omega⟩
  have n14 : IsFusible (503/256 : ℚ) ∧ 13 ≤ hmax (503/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n13.1 (by rw [abs_lt]; constructor <;> norm_num) (show (503/256 : ℚ) = ((255/256 : ℚ) + (495/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n13.2; omega⟩
  have n15 : IsFusible (507/256 : ℚ) ∧ 14 ≤ hmax (507/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n14.1 (by rw [abs_lt]; constructor <;> norm_num) (show (507/256 : ℚ) = ((255/256 : ℚ) + (503/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n14.2; omega⟩
  have n16 : IsFusible (509/256 : ℚ) ∧ 15 ≤ hmax (509/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n15.1 (by rw [abs_lt]; constructor <;> norm_num) (show (509/256 : ℚ) = ((255/256 : ℚ) + (507/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n15.2; omega⟩
  have n17 : IsFusible (255/128 : ℚ) ∧ 16 ≤ hmax (255/128 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n16.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/128 : ℚ) = ((255/256 : ℚ) + (509/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n16.2; omega⟩
  have n18 : IsFusible (541/256 : ℚ) ∧ 17 ≤ hmax (541/256 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n17.1 (by rw [abs_lt]; constructor <;> norm_num) (show (541/256 : ℚ) = ((79/64 : ℚ) + (255/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n17.2; omega⟩
  exact n18

theorem fus_n271_128 : IsFusible (271/128 : ℚ) ∧ 17 ≤ hmax (271/128 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (159/128 : ℚ) ∧ 7 ≤ hmax (159/128 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (159/128 : ℚ) = ((1/2 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n6.2; omega⟩
  have n8 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n6.2; omega⟩
  have n9 : IsFusible (255/256 : ℚ) ∧ 8 ≤ hmax (255/256 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/256 : ℚ) = ((0 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n8.2; omega⟩
  have n10 : IsFusible (383/256 : ℚ) ∧ 9 ≤ hmax (383/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (383/256 : ℚ) = ((255/256 : ℚ) + (255/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n9.2; omega⟩
  have n11 : IsFusible (447/256 : ℚ) ∧ 10 ≤ hmax (447/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (447/256 : ℚ) = ((255/256 : ℚ) + (383/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n10.2; omega⟩
  have n12 : IsFusible (479/256 : ℚ) ∧ 11 ≤ hmax (479/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (479/256 : ℚ) = ((255/256 : ℚ) + (447/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n11.2; omega⟩
  have n13 : IsFusible (495/256 : ℚ) ∧ 12 ≤ hmax (495/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (495/256 : ℚ) = ((255/256 : ℚ) + (479/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n12.2; omega⟩
  have n14 : IsFusible (503/256 : ℚ) ∧ 13 ≤ hmax (503/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n13.1 (by rw [abs_lt]; constructor <;> norm_num) (show (503/256 : ℚ) = ((255/256 : ℚ) + (495/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n13.2; omega⟩
  have n15 : IsFusible (507/256 : ℚ) ∧ 14 ≤ hmax (507/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n14.1 (by rw [abs_lt]; constructor <;> norm_num) (show (507/256 : ℚ) = ((255/256 : ℚ) + (503/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n14.2; omega⟩
  have n16 : IsFusible (509/256 : ℚ) ∧ 15 ≤ hmax (509/256 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n15.1 (by rw [abs_lt]; constructor <;> norm_num) (show (509/256 : ℚ) = ((255/256 : ℚ) + (507/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n15.2; omega⟩
  have n17 : IsFusible (255/128 : ℚ) ∧ 16 ≤ hmax (255/128 : ℚ) := by
    have f := Splits.fuse_lb n9.1 n16.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/128 : ℚ) = ((255/256 : ℚ) + (509/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n9.2; have := n16.2; omega⟩
  have n18 : IsFusible (271/128 : ℚ) ∧ 17 ≤ hmax (271/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n17.1 (by rw [abs_lt]; constructor <;> norm_num) (show (271/128 : ℚ) = ((159/128 : ℚ) + (255/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n17.2; omega⟩
  exact n18

theorem fus_n543_256 : IsFusible (543/256 : ℚ) ∧ 19 ≤ hmax (543/256 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n6.2; omega⟩
  have n8 : IsFusible (319/256 : ℚ) ∧ 8 ≤ hmax (319/256 : ℚ) := by
    have f := Splits.fuse_lb n1.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (319/256 : ℚ) = ((1/2 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n1.2; have := n7.2; omega⟩
  have n9 : IsFusible (255/256 : ℚ) ∧ 8 ≤ hmax (255/256 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (255/256 : ℚ) = ((0 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n7.2; omega⟩
  have n10 : IsFusible (511/512 : ℚ) ∧ 9 ≤ hmax (511/512 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (511/512 : ℚ) = ((0 : ℚ) + (255/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n9.2; omega⟩
  have n11 : IsFusible (767/512 : ℚ) ∧ 10 ≤ hmax (767/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (767/512 : ℚ) = ((511/512 : ℚ) + (511/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n10.2; omega⟩
  have n12 : IsFusible (895/512 : ℚ) ∧ 11 ≤ hmax (895/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (895/512 : ℚ) = ((511/512 : ℚ) + (767/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n11.2; omega⟩
  have n13 : IsFusible (959/512 : ℚ) ∧ 12 ≤ hmax (959/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n12.1 (by rw [abs_lt]; constructor <;> norm_num) (show (959/512 : ℚ) = ((511/512 : ℚ) + (895/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n12.2; omega⟩
  have n14 : IsFusible (991/512 : ℚ) ∧ 13 ≤ hmax (991/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n13.1 (by rw [abs_lt]; constructor <;> norm_num) (show (991/512 : ℚ) = ((511/512 : ℚ) + (959/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n13.2; omega⟩
  have n15 : IsFusible (1007/512 : ℚ) ∧ 14 ≤ hmax (1007/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n14.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1007/512 : ℚ) = ((511/512 : ℚ) + (991/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n14.2; omega⟩
  have n16 : IsFusible (1015/512 : ℚ) ∧ 15 ≤ hmax (1015/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n15.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1015/512 : ℚ) = ((511/512 : ℚ) + (1007/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n15.2; omega⟩
  have n17 : IsFusible (1019/512 : ℚ) ∧ 16 ≤ hmax (1019/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n16.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1019/512 : ℚ) = ((511/512 : ℚ) + (1015/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n16.2; omega⟩
  have n18 : IsFusible (1021/512 : ℚ) ∧ 17 ≤ hmax (1021/512 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n17.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1021/512 : ℚ) = ((511/512 : ℚ) + (1019/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n17.2; omega⟩
  have n19 : IsFusible (511/256 : ℚ) ∧ 18 ≤ hmax (511/256 : ℚ) := by
    have f := Splits.fuse_lb n10.1 n18.1 (by rw [abs_lt]; constructor <;> norm_num) (show (511/256 : ℚ) = ((511/512 : ℚ) + (1021/512 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n10.2; have := n18.2; omega⟩
  have n20 : IsFusible (543/256 : ℚ) ∧ 19 ≤ hmax (543/256 : ℚ) := by
    have f := Splits.fuse_lb n8.1 n19.1 (by rw [abs_lt]; constructor <;> norm_num) (show (543/256 : ℚ) = ((319/256 : ℚ) + (511/256 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n8.2; have := n19.2; omega⟩
  exact n20

theorem fus_n31_16 : IsFusible (31/16 : ℚ) ∧ 10 ≤ hmax (31/16 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (47/32 : ℚ) ∧ 6 ≤ hmax (47/32 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (47/32 : ℚ) = ((31/32 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n5.2; omega⟩
  have n7 : IsFusible (55/32 : ℚ) ∧ 7 ≤ hmax (55/32 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (55/32 : ℚ) = ((31/32 : ℚ) + (47/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n6.2; omega⟩
  have n8 : IsFusible (59/32 : ℚ) ∧ 8 ≤ hmax (59/32 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (59/32 : ℚ) = ((31/32 : ℚ) + (55/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n7.2; omega⟩
  have n9 : IsFusible (61/32 : ℚ) ∧ 9 ≤ hmax (61/32 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (61/32 : ℚ) = ((31/32 : ℚ) + (59/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n8.2; omega⟩
  have n10 : IsFusible (31/16 : ℚ) ∧ 10 ≤ hmax (31/16 : ℚ) := by
    have f := Splits.fuse_lb n5.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/16 : ℚ) = ((31/32 : ℚ) + (61/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n5.2; have := n9.2; omega⟩
  exact n10

theorem fus_n63_32 : IsFusible (63/32 : ℚ) ∧ 12 ≤ hmax (63/32 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (95/64 : ℚ) ∧ 7 ≤ hmax (95/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (95/64 : ℚ) = ((63/64 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n6.2; omega⟩
  have n8 : IsFusible (111/64 : ℚ) ∧ 8 ≤ hmax (111/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (111/64 : ℚ) = ((63/64 : ℚ) + (95/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n7.2; omega⟩
  have n9 : IsFusible (119/64 : ℚ) ∧ 9 ≤ hmax (119/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (119/64 : ℚ) = ((63/64 : ℚ) + (111/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n8.2; omega⟩
  have n10 : IsFusible (123/64 : ℚ) ∧ 10 ≤ hmax (123/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (123/64 : ℚ) = ((63/64 : ℚ) + (119/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n9.2; omega⟩
  have n11 : IsFusible (125/64 : ℚ) ∧ 11 ≤ hmax (125/64 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (125/64 : ℚ) = ((63/64 : ℚ) + (123/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n10.2; omega⟩
  have n12 : IsFusible (63/32 : ℚ) ∧ 12 ≤ hmax (63/32 : ℚ) := by
    have f := Splits.fuse_lb n6.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/32 : ℚ) = ((63/64 : ℚ) + (125/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n6.2; have := n11.2; omega⟩
  exact n12

theorem fus_n251_128 : IsFusible (251/128 : ℚ) ∧ 12 ≤ hmax (251/128 : ℚ) := by
  have n0 : IsFusible (0 : ℚ) ∧ 0 ≤ hmax (0 : ℚ) := ⟨IsFusible.zero, Nat.zero_le _⟩
  have n1 : IsFusible (1/2 : ℚ) ∧ 1 ≤ hmax (1/2 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n0.1 (by rw [abs_lt]; constructor <;> norm_num) (show (1/2 : ℚ) = ((0 : ℚ) + (0 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n0.2; omega⟩
  have n2 : IsFusible (3/4 : ℚ) ∧ 2 ≤ hmax (3/4 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n1.1 (by rw [abs_lt]; constructor <;> norm_num) (show (3/4 : ℚ) = ((0 : ℚ) + (1/2 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n1.2; omega⟩
  have n3 : IsFusible (7/8 : ℚ) ∧ 3 ≤ hmax (7/8 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n2.1 (by rw [abs_lt]; constructor <;> norm_num) (show (7/8 : ℚ) = ((0 : ℚ) + (3/4 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n2.2; omega⟩
  have n4 : IsFusible (15/16 : ℚ) ∧ 4 ≤ hmax (15/16 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n3.1 (by rw [abs_lt]; constructor <;> norm_num) (show (15/16 : ℚ) = ((0 : ℚ) + (7/8 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n3.2; omega⟩
  have n5 : IsFusible (31/32 : ℚ) ∧ 5 ≤ hmax (31/32 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n4.1 (by rw [abs_lt]; constructor <;> norm_num) (show (31/32 : ℚ) = ((0 : ℚ) + (15/16 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n4.2; omega⟩
  have n6 : IsFusible (63/64 : ℚ) ∧ 6 ≤ hmax (63/64 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n5.1 (by rw [abs_lt]; constructor <;> norm_num) (show (63/64 : ℚ) = ((0 : ℚ) + (31/32 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n5.2; omega⟩
  have n7 : IsFusible (127/128 : ℚ) ∧ 7 ≤ hmax (127/128 : ℚ) := by
    have f := Splits.fuse_lb n0.1 n6.1 (by rw [abs_lt]; constructor <;> norm_num) (show (127/128 : ℚ) = ((0 : ℚ) + (63/64 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n0.2; have := n6.2; omega⟩
  have n8 : IsFusible (191/128 : ℚ) ∧ 8 ≤ hmax (191/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n7.1 (by rw [abs_lt]; constructor <;> norm_num) (show (191/128 : ℚ) = ((127/128 : ℚ) + (127/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n7.2; omega⟩
  have n9 : IsFusible (223/128 : ℚ) ∧ 9 ≤ hmax (223/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n8.1 (by rw [abs_lt]; constructor <;> norm_num) (show (223/128 : ℚ) = ((127/128 : ℚ) + (191/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n8.2; omega⟩
  have n10 : IsFusible (239/128 : ℚ) ∧ 10 ≤ hmax (239/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n9.1 (by rw [abs_lt]; constructor <;> norm_num) (show (239/128 : ℚ) = ((127/128 : ℚ) + (223/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n9.2; omega⟩
  have n11 : IsFusible (247/128 : ℚ) ∧ 11 ≤ hmax (247/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n10.1 (by rw [abs_lt]; constructor <;> norm_num) (show (247/128 : ℚ) = ((127/128 : ℚ) + (239/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n10.2; omega⟩
  have n12 : IsFusible (251/128 : ℚ) ∧ 12 ≤ hmax (251/128 : ℚ) := by
    have f := Splits.fuse_lb n7.1 n11.1 (by rw [abs_lt]; constructor <;> norm_num) (show (251/128 : ℚ) = ((127/128 : ℚ) + (247/128 : ℚ) + 1)/2 by norm_num)
    exact ⟨f.1, by have := n7.2; have := n11.2; omega⟩
  exact n12

end FusibleNumber.TheoremC.HeightBridge.SW
