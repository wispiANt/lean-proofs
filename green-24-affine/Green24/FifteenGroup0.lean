module

public import Green24.Fourteen
public import Green24.Envelope

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

theorem group14Row0 : every (14-0) (screenBatch 14 0) = true := by decide +kernel

private theorem part1_13 : screenBatch 14 1 13 = true := by decide +kernel
private theorem part1_12 : screenBatch 14 1 12 = true := by decide +kernel
private theorem part1_11 : screenBatch 14 1 11 = true := by decide +kernel
private theorem part1_10 : screenBatch 14 1 10 = true := by decide +kernel
private theorem part1_9 : screenBatch 14 1 9 = true := by decide +kernel
private theorem part1_8 : screenBatch 14 1 8 = true := by decide +kernel
private theorem part1_7 : screenBatch 14 1 7 = true := by decide +kernel
private theorem part1_6 : screenBatch 14 1 6 = true := by decide +kernel
private theorem part1_5 : screenBatch 14 1 5 = true := by decide +kernel
private theorem part1_4 : screenBatch 14 1 4 = true := by decide +kernel
private theorem part1_3 : screenBatch 14 1 3 = true := by decide +kernel
private theorem part1_2 : screenBatch 14 1 2 = true := by decide +kernel
private theorem part1_1 : screenBatch 14 1 1 = true := by decide +kernel
private theorem part1_0 : screenBatch 14 1 0 = true := by decide +kernel

theorem group14Row1 : every (14-1) (screenBatch 14 1) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part1_13,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_12,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_11,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part1_1,?_⟩
  exact part1_0

private theorem part2_12 : screenBatch 14 2 12 = true := by decide +kernel
private theorem part2_11 : screenBatch 14 2 11 = true := by decide +kernel
private theorem part2_10 : screenBatch 14 2 10 = true := by decide +kernel
private theorem part2_9 : screenBatch 14 2 9 = true := by decide +kernel
private theorem part2_8 : screenBatch 14 2 8 = true := by decide +kernel
private theorem part2_7 : screenBatch 14 2 7 = true := by decide +kernel
private theorem part2_6 : screenBatch 14 2 6 = true := by decide +kernel
private theorem part2_5 : screenBatch 14 2 5 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part2_4 : screenBatch 14 2 4 = true := by decide +kernel
private theorem part2_3 : screenBatch 14 2 3 = true := by decide +kernel
private theorem part2_2 : screenBatch 14 2 2 = true := by decide +kernel
private theorem part2_1 : screenBatch 14 2 1 = true := by decide +kernel
private theorem part2_0 : screenBatch 14 2 0 = true := by decide +kernel

theorem group14Row2 : every (14-2) (screenBatch 14 2) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part2_12,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_11,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part2_1,?_⟩
  exact part2_0

end Green24
