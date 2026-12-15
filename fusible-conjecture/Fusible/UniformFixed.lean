module

public import Fusible.UniformFrontierCenters

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open Theorem6 (bit)
open GapA2 (gapOf)

-- The cases below are machine-generated; Lean checks each one.


private theorem window_base_1_1 : IsFusible (1 : ℚ) ∧ hmax (1 : ℚ) = 2 :=
  ⟨R2.one_fus,R2.hmax_one_eq⟩

private theorem window_base_9_8 : IsFusible (9/8 : ℚ) ∧ hmax (9/8 : ℚ) = 3 := by
  have d : Theorem6.Digits [1, 2, 3] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 2, 3]=(9/8 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_19_16 : IsFusible (19/16 : ℚ) ∧ hmax (19/16 : ℚ) = 4 := by
  have d : Theorem6.Digits [1, 2, 4] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 2, 4]=(19/16 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_39_32 : IsFusible (39/32 : ℚ) ∧ hmax (39/32 : ℚ) = 5 := by
  have d : Theorem6.Digits [1, 2, 5] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 2, 5]=(39/32 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_79_64 : IsFusible (79/64 : ℚ) ∧ hmax (79/64 : ℚ) = 6 := by
  have d : Theorem6.Digits [1, 2, 6] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 2, 6]=(79/64 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_159_128 : IsFusible (159/128 : ℚ) ∧ hmax (159/128 : ℚ) = 7 := by
  have d : Theorem6.Digits [1, 2, 7] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 2, 7]=(159/128 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_43_32 : IsFusible (43/32 : ℚ) ∧ hmax (43/32 : ℚ) = 5 := by
  have d : Theorem6.Digits [1, 3, 5] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 3, 5]=(43/32 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_87_64 : IsFusible (87/64 : ℚ) ∧ hmax (87/64 : ℚ) = 6 := by
  have d : Theorem6.Digits [1, 3, 6] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 3, 6]=(87/64 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_45_32 : IsFusible (45/32 : ℚ) ∧ hmax (45/32 : ℚ) = 5 := by
  have d : Theorem6.Digits [1, 4, 5] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 4, 5]=(45/32 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_187_128 : IsFusible (187/128 : ℚ) ∧ hmax (187/128 : ℚ) = 7 := by
  have d : Theorem6.Digits [1, 5, 7] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [1, 5, 7]=(187/128 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_49_32 : IsFusible (49/32 : ℚ) ∧ hmax (49/32 : ℚ) = 5 := by
  have d : Theorem6.Digits [2, 3, 4, 5] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 3, 4, 5]=(49/32 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_203_128 : IsFusible (203/128 : ℚ) ∧ hmax (203/128 : ℚ) = 7 := by
  have d : Theorem6.Digits [2, 3, 5, 7] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 3, 5, 7]=(203/128 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_13_8 : IsFusible (13/8 : ℚ) ∧ hmax (13/8 : ℚ) = 5 := by
  have d : Theorem6.Digits [2, 3] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 3]=(13/8 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_105_64 : IsFusible (105/64 : ℚ) ∧ hmax (105/64 : ℚ) = 6 := by
  have d : Theorem6.Digits [2, 4, 5, 6] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 4, 5, 6]=(105/64 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_211_128 : IsFusible (211/128 : ℚ) ∧ hmax (211/128 : ℚ) = 7 := by
  have d : Theorem6.Digits [2, 4, 5, 7] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 4, 5, 7]=(211/128 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_423_256 : IsFusible (423/256 : ℚ) ∧ hmax (423/256 : ℚ) = 8 := by
  have d : Theorem6.Digits [2, 4, 5, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 4, 5, 8]=(423/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_847_512 : IsFusible (847/512 : ℚ) ∧ hmax (847/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [2, 4, 5, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2, 4, 5, 9]=(847/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_7_4 : IsFusible (7/4 : ℚ) ∧ hmax (7/4 : ℚ) = 6 := by
  have d : Theorem6.Digits [2] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [2]=(7/4 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_225_128 : IsFusible (225/128 : ℚ) ∧ hmax (225/128 : ℚ) = 7 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 7] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 7]=(225/128 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_451_256 : IsFusible (451/256 : ℚ) ∧ hmax (451/256 : ℚ) = 8 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 8]=(451/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_903_512 : IsFusible (903/512 : ℚ) ∧ hmax (903/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 9]=(903/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1807_1024 : IsFusible (1807/1024 : ℚ) ∧ hmax (1807/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 10]=(1807/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_3615_2048 : IsFusible (3615/2048 : ℚ) ∧ hmax (3615/2048 : ℚ) = 11 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 11] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 11]=(3615/2048 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_7231_4096 : IsFusible (7231/4096 : ℚ) ∧ hmax (7231/4096 : ℚ) = 12 := by
  have d : Theorem6.Digits [3, 4, 5, 6, 12] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6, 12]=(7231/4096 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_113_64 : IsFusible (113/64 : ℚ) ∧ hmax (113/64 : ℚ) = 7 := by
  have d : Theorem6.Digits [3, 4, 5, 6] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 6]=(113/64 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_453_256 : IsFusible (453/256 : ℚ) ∧ hmax (453/256 : ℚ) = 8 := by
  have d : Theorem6.Digits [3, 4, 5, 7, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 7, 8]=(453/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_907_512 : IsFusible (907/512 : ℚ) ∧ hmax (907/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 5, 7, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 7, 9]=(907/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1815_1024 : IsFusible (1815/1024 : ℚ) ∧ hmax (1815/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 5, 7, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 7, 10]=(1815/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_3631_2048 : IsFusible (3631/2048 : ℚ) ∧ hmax (3631/2048 : ℚ) = 11 := by
  have d : Theorem6.Digits [3, 4, 5, 7, 11] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 7, 11]=(3631/2048 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_909_512 : IsFusible (909/512 : ℚ) ∧ hmax (909/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 5, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 8, 9]=(909/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1819_1024 : IsFusible (1819/1024 : ℚ) ∧ hmax (1819/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 5, 8, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 8, 10]=(1819/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_3639_2048 : IsFusible (3639/2048 : ℚ) ∧ hmax (3639/2048 : ℚ) = 11 := by
  have d : Theorem6.Digits [3, 4, 5, 8, 11] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 8, 11]=(3639/2048 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_455_256 : IsFusible (455/256 : ℚ) ∧ hmax (455/256 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 5, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 8]=(455/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1821_1024 : IsFusible (1821/1024 : ℚ) ∧ hmax (1821/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 5, 9, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 9, 10]=(1821/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_911_512 : IsFusible (911/512 : ℚ) ∧ hmax (911/512 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 5, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 9]=(911/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_3645_2048 : IsFusible (3645/2048 : ℚ) ∧ hmax (3645/2048 : ℚ) = 11 := by
  have d : Theorem6.Digits [3, 4, 5, 10, 11] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 10, 11]=(3645/2048 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1823_1024 : IsFusible (1823/1024 : ℚ) ∧ hmax (1823/1024 : ℚ) = 11 := by
  have d : Theorem6.Digits [3, 4, 5, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5, 10]=(1823/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_57_32 : IsFusible (57/32 : ℚ) ∧ hmax (57/32 : ℚ) = 7 := by
  have d : Theorem6.Digits [3, 4, 5] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 5]=(57/32 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_457_256 : IsFusible (457/256 : ℚ) ∧ hmax (457/256 : ℚ) = 8 := by
  have d : Theorem6.Digits [3, 4, 6, 7, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 7, 8]=(457/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_915_512 : IsFusible (915/512 : ℚ) ∧ hmax (915/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 6, 7, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 7, 9]=(915/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1831_1024 : IsFusible (1831/1024 : ℚ) ∧ hmax (1831/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 6, 7, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 7, 10]=(1831/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_917_512 : IsFusible (917/512 : ℚ) ∧ hmax (917/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 6, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 8, 9]=(917/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1835_1024 : IsFusible (1835/1024 : ℚ) ∧ hmax (1835/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 6, 8, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 8, 10]=(1835/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_459_256 : IsFusible (459/256 : ℚ) ∧ hmax (459/256 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 6, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 8]=(459/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_919_512 : IsFusible (919/512 : ℚ) ∧ hmax (919/512 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 6, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 6, 9]=(919/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_921_512 : IsFusible (921/512 : ℚ) ∧ hmax (921/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 7, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 7, 8, 9]=(921/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_1843_1024 : IsFusible (1843/1024 : ℚ) ∧ hmax (1843/1024 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 7, 8, 10] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 7, 8, 10]=(1843/1024 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_461_256 : IsFusible (461/256 : ℚ) ∧ hmax (461/256 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 4, 7, 8] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 7, 8]=(461/256 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_923_512 : IsFusible (923/512 : ℚ) ∧ hmax (923/512 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 7, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 7, 9]=(923/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_925_512 : IsFusible (925/512 : ℚ) ∧ hmax (925/512 : ℚ) = 10 := by
  have d : Theorem6.Digits [3, 4, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 4, 8, 9]=(925/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_931_512 : IsFusible (931/512 : ℚ) ∧ hmax (931/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 5, 6, 7, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 5, 6, 7, 9]=(931/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_933_512 : IsFusible (933/512 : ℚ) ∧ hmax (933/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 5, 6, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 5, 6, 8, 9]=(933/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_937_512 : IsFusible (937/512 : ℚ) ∧ hmax (937/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 5, 7, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 5, 7, 8, 9]=(937/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_945_512 : IsFusible (945/512 : ℚ) ∧ hmax (945/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [3, 6, 7, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [3, 6, 7, 8, 9]=(945/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

private theorem window_base_961_512 : IsFusible (961/512 : ℚ) ∧ hmax (961/512 : ℚ) = 9 := by
  have d : Theorem6.Digits [4, 5, 6, 7, 8, 9] := by
    norm_num [Theorem6.Digits,Theorem6.Ordered,List.pairwise_cons]
  have b := Theorem6.level_one_height d
  have f := b.1.mpr (by decide)
  have h := b.2.2 f
  have eq : Theorem6.Point 1 [4, 5, 6, 7, 8, 9]=(961/512 : ℚ) := by
    norm_num [Theorem6.Point,Theorem6.value,bit]
  rw [eq] at f h
  exact ⟨f,by norm_num [Theorem6.endBit] at h; exact h⟩

theorem uniform_fixed_vacant_11_4416 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (69/32 : ℚ) (5829/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (19/16 : ℚ)) (e := (1891/1024 : ℚ)) (W := (6113/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25038848,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_9_8.1 window_base_9_8.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_945_512.1 window_base_945_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4448 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (139/64 : ℚ) (5797/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (1875/1024 : ℚ)) (W := (6097/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨24973312,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_9_8.1 window_base_9_8.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_937_512.1 window_base_937_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4464 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (279/128 : ℚ) (5781/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (1867/1024 : ℚ)) (W := (6089/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨24940544,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_9_8.1 window_base_9_8.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_933_512.1 window_base_933_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4472 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (559/256 : ℚ) (5773/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (1863/1024 : ℚ)) (W := (6085/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨24924160,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_9_8.1 window_base_9_8.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_931_512.1 window_base_931_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4508 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (1127/512 : ℚ) (5737/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (1845/1024 : ℚ)) (W := (6127/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25096192,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_461_256.1 window_base_461_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4512 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (141/64 : ℚ) (5733/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (1843/1024 : ℚ)) (W := (6129/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25104384,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_921_512.1 window_base_921_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4524 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (1131/512 : ℚ) (5721/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (1837/1024 : ℚ)) (W := (6119/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25063424,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_459_256.1 window_base_459_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4528 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (283/128 : ℚ) (5717/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (1835/1024 : ℚ)) (W := (6121/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25071616,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_917_512.1 window_base_917_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4536 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (567/256 : ℚ) (5709/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (1831/1024 : ℚ)) (W := (6117/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25055232,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_915_512.1 window_base_915_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4538 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2269/1024 : ℚ) (5707/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (1831/1024 : ℚ)) (W := (6113/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25038848,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_457_256.1 window_base_457_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4539 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4539/2048 : ℚ) (2853/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (915/512 : ℚ)) (W := (3057/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25042944,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_457_256.1 window_base_457_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4556 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (1139/512 : ℚ) (5689/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (1821/1024 : ℚ)) (W := (6135/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25128960,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_455_256.1 window_base_455_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4560 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (285/128 : ℚ) (5685/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (1819/1024 : ℚ)) (W := (6137/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25137152,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_909_512.1 window_base_909_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4568 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (571/256 : ℚ) (5677/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (1815/1024 : ℚ)) (W := (6133/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25120768,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_907_512.1 window_base_907_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4570 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2285/1024 : ℚ) (5675/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (1815/1024 : ℚ)) (W := (6129/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25104384,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_453_256.1 window_base_453_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4571 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4571/2048 : ℚ) (2837/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (907/512 : ℚ)) (W := (3065/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25108480,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_453_256.1 window_base_453_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4584 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (573/256 : ℚ) (5661/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (1807/1024 : ℚ)) (W := (6141/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25153536,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_903_512.1 window_base_903_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4586 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2293/1024 : ℚ) (5659/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (1807/1024 : ℚ)) (W := (6137/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25137152,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_451_256.1 window_base_451_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4587 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4587/2048 : ℚ) (2829/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (903/512 : ℚ)) (W := (3069/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25141248,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_451_256.1 window_base_451_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4588 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (1147/512 : ℚ) (5657/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (903/512 : ℚ)) (W := (3069/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25141248,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_451_256.1 window_base_451_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4590 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2295/1024 : ℚ) (5655/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (1807/1024 : ℚ)) (W := (6135/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25128960,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4591 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4591/2048 : ℚ) (2827/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (1279/1024 : ℚ)) (e := (903/512 : ℚ)) (W := (6135/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25128960,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4593 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4593/2048 : ℚ) (1413/512 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (451/256 : ℚ)) (W := (1535/512 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25149440,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_159_128.1 window_base_159_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4808 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (601/256 : ℚ) (5437/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (87/64 : ℚ)) (e := (1695/1024 : ℚ)) (W := (6133/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25120768,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_847_512.1 window_base_847_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4812 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (1203/512 : ℚ) (5433/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (87/64 : ℚ)) (e := (847/512 : ℚ)) (W := (3067/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25124864,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_423_256.1 window_base_423_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4814 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2407/1024 : ℚ) (5431/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (87/64 : ℚ)) (e := (1695/1024 : ℚ)) (W := (6133/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25120768,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_211_128.1 window_base_211_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4815 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4815/2048 : ℚ) (2715/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (87/64 : ℚ)) (e := (847/512 : ℚ)) (W := (3067/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25124864,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_211_128.1 window_base_211_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4816 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (301/128 : ℚ) (5429/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (87/64 : ℚ)) (e := (847/512 : ℚ)) (W := (3067/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25124864,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_211_128.1 window_base_211_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4822 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2411/1024 : ℚ) (5423/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (175/128 : ℚ)) (e := (1695/1024 : ℚ)) (W := (6125/2048 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25088000,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_105_64.1 window_base_105_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4823 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4823/2048 : ℚ) (2711/1024 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (175/128 : ℚ)) (e := (847/512 : ℚ)) (W := (3063/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25092096,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_105_64.1 window_base_105_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4829 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4829/2048 : ℚ) (677/256 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (703/512 : ℚ)) (e := (211/128 : ℚ)) (W := (3063/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25092096,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_43_32.1 window_base_43_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_105_64.1 window_base_105_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_4944 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (309/128 : ℚ) (5301/2048 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (91/64 : ℚ)) (e := (815/512 : ℚ)) (W := (3067/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25124864,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_45_32.1 window_base_45_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_203_128.1 window_base_203_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_11_5045 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (5045/2048 : ℚ) (325/128 : ℚ) (bit 11) t := by
  refine frontier_uniform_fixed_box_vacant (c := (751/512 : ℚ)) (e := (99/64 : ℚ)) (W := (3067/1024 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25124864,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_187_128.1 window_base_187_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_49_32.1 window_base_49_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_8703 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (8703/4096 : ℚ) (5893/2048 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (2559/2048 : ℚ)) (e := (1923/1024 : ℚ)) (W := (12035/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨24647680,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 8) window_base_1_1.1 window_base_1_1.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_961_512.1 window_base_961_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_8992 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (281/128 : ℚ) (11497/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (3701/2048 : ℚ)) (W := (12243/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25073664,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_925_512.1 window_base_925_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9008 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (563/256 : ℚ) (11481/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (3693/2048 : ℚ)) (W := (12251/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25090048,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_923_512.1 window_base_923_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9020 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2255/1024 : ℚ) (11469/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (3687/2048 : ℚ)) (W := (12257/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25102336,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1843_1024.1 window_base_1843_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9022 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4511/2048 : ℚ) (11467/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (39/32 : ℚ)) (e := (3687/2048 : ℚ)) (W := (12257/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25102336,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_921_512.1 window_base_921_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9040 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (565/256 : ℚ) (11449/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3677/2048 : ℚ)) (W := (12235/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25057280,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_919_512.1 window_base_919_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9052 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2263/1024 : ℚ) (11437/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3671/2048 : ℚ)) (W := (12241/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25069568,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1835_1024.1 window_base_1835_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9054 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4527/2048 : ℚ) (11435/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3671/2048 : ℚ)) (W := (12241/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25069568,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_917_512.1 window_base_917_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9068 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2267/1024 : ℚ) (11421/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3663/2048 : ℚ)) (W := (12233/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25053184,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1831_1024.1 window_base_1831_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9070 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4535/2048 : ℚ) (11419/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3663/2048 : ℚ)) (W := (12233/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25053184,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_915_512.1 window_base_915_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9082 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4541/2048 : ℚ) (11407/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (3663/2048 : ℚ)) (W := (12221/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25028608,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 4) window_base_19_16.1 window_base_19_16.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_57_32.1 window_base_57_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9104 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (569/256 : ℚ) (11385/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3645/2048 : ℚ)) (W := (12267/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25122816,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_911_512.1 window_base_911_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9108 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2277/1024 : ℚ) (11381/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3643/2048 : ℚ)) (W := (12269/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25126912,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1821_1024.1 window_base_1821_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9110 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4555/2048 : ℚ) (11379/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3643/2048 : ℚ)) (W := (12269/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25126912,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_455_256.1 window_base_455_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9116 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2279/1024 : ℚ) (11373/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3639/2048 : ℚ)) (W := (12273/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25135104,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1819_1024.1 window_base_1819_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9118 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4559/2048 : ℚ) (11371/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (3639/2048 : ℚ)) (W := (12273/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25135104,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_909_512.1 window_base_909_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9132 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2283/1024 : ℚ) (11357/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3631/2048 : ℚ)) (W := (12265/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25118720,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1815_1024.1 window_base_1815_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9134 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4567/2048 : ℚ) (11355/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3631/2048 : ℚ)) (W := (12265/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25118720,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_907_512.1 window_base_907_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9138 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4569/2048 : ℚ) (11351/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (3631/2048 : ℚ)) (W := (12257/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25102336,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_453_256.1 window_base_453_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9146 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4573/2048 : ℚ) (11343/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (3631/2048 : ℚ)) (W := (12253/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25094144,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_113_64.1 window_base_113_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9164 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2291/1024 : ℚ) (11325/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3615/2048 : ℚ)) (W := (12281/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25151488,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1807_1024.1 window_base_1807_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9166 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4583/2048 : ℚ) (11323/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (3615/2048 : ℚ)) (W := (12281/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25151488,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_903_512.1 window_base_903_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9170 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4585/2048 : ℚ) (11319/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (3615/2048 : ℚ)) (W := (12273/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25135104,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_451_256.1 window_base_451_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9178 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4589/2048 : ℚ) (11311/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (3615/2048 : ℚ)) (W := (12269/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25126912,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9194 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4597/2048 : ℚ) (11295/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (3615/2048 : ℚ)) (W := (12269/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25126912,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_159_128.1 window_base_159_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 4) window_base_7_4.1 window_base_7_4.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_12_9674 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4837/2048 : ℚ) (10815/4096 : ℚ) (bit 12) t := by
  refine frontier_uniform_fixed_box_vacant (c := (175/128 : ℚ)) (e := (3391/2048 : ℚ)) (W := (12249/4096 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25085952,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_87_64.1 window_base_87_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 5) window_base_13_8.1 window_base_13_8.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18200 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (2275/1024 : ℚ) (22777/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7293/4096 : ℚ)) (W := (24531/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25119744,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_1823_1024.1 window_base_1823_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18204 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4551/2048 : ℚ) (22773/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7291/4096 : ℚ)) (W := (24533/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25121792,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_3645_2048.1 window_base_3645_2048.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18206 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9103/4096 : ℚ) (22771/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7291/4096 : ℚ)) (W := (24533/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25121792,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_911_512.1 window_base_911_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18228 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4557/2048 : ℚ) (22749/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7279/4096 : ℚ)) (W := (24545/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25134080,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_3639_2048.1 window_base_3639_2048.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18230 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9115/4096 : ℚ) (22747/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7279/4096 : ℚ)) (W := (24545/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25134080,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_1819_1024.1 window_base_1819_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18234 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9117/4096 : ℚ) (22743/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (79/64 : ℚ)) (e := (7279/4096 : ℚ)) (W := (24545/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25134080,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_909_512.1 window_base_909_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18260 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4565/2048 : ℚ) (22717/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7263/4096 : ℚ)) (W := (24529/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25117696,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_3631_2048.1 window_base_3631_2048.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18262 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9131/4096 : ℚ) (22715/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7263/4096 : ℚ)) (W := (24529/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25117696,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_1815_1024.1 window_base_1815_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18266 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9133/4096 : ℚ) (22711/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7263/4096 : ℚ)) (W := (24529/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25117696,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_907_512.1 window_base_907_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18290 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9145/4096 : ℚ) (22687/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (7263/4096 : ℚ)) (W := (24505/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25093120,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 3) window_base_39_32.1 window_base_39_32.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 4) window_base_113_64.1 window_base_113_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18324 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (4581/2048 : ℚ) (22653/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24561/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25150464,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_3615_2048.1 window_base_3615_2048.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18326 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9163/4096 : ℚ) (22651/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24561/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25150464,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_1807_1024.1 window_base_1807_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18330 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9165/4096 : ℚ) (22647/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24561/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25150464,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_903_512.1 window_base_903_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18338 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9169/4096 : ℚ) (22639/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (319/256 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24545/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25134080,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_451_256.1 window_base_451_256.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18354 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9177/4096 : ℚ) (22623/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24537/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25125888,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 4) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_13_18386 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9193/4096 : ℚ) (22591/8192 : ℚ) (bit 13) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (7231/4096 : ℚ)) (W := (24537/8192 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25125888,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_159_128.1 window_base_159_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 5) window_base_7_4.1 window_base_7_4.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36644 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (9161/4096 : ℚ) (45309/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49121/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25149952,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 0) window_base_7231_4096.1 window_base_7231_4096.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36646 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (18323/8192 : ℚ) (45307/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49121/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25149952,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 1) window_base_3615_2048.1 window_base_3615_2048.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36650 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (18325/8192 : ℚ) (45303/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49121/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25149952,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 2) window_base_1807_1024.1 window_base_1807_1024.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36658 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (18329/8192 : ℚ) (45295/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (159/128 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49121/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25149952,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 0) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 3) window_base_903_512.1 window_base_903_512.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36706 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (18353/8192 : ℚ) (45247/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49073/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25125376,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 2) window_base_79_64.1 window_base_79_64.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 5) window_base_225_128.1 window_base_225_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_14_36770 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (18385/8192 : ℚ) (45183/16384 : ℚ) (bit 14) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (14463/8192 : ℚ)) (W := (49073/16384 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25125376,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_159_128.1 window_base_159_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 6) window_base_7_4.1 window_base_7_4.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem uniform_fixed_vacant_15_73538 (t : ℚ) (tp : 0<t) (tu : t<256*gapOf (6145/2048:ℚ)) :
    OpenBoxVacant (36769/16384 : ℚ) (90367/32768 : ℚ) (bit 15) t := by
  refine frontier_uniform_fixed_box_vacant (c := (639/512 : ℚ)) (e := (28927/16384 : ℚ)) (W := (98145/32768 : ℚ)) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨25125120,by decide +kernel⟩ tp tu
  · exact fixed_window_map_of_base (n := 1) window_base_159_128.1 window_base_159_128.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fixed_window_map_of_base (n := 7) window_base_7_4.1 window_base_7_4.2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.uniform_fixed_vacant_11_4416
