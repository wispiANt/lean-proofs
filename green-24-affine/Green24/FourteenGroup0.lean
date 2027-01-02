module

public import Green24.Thirteen
public import Green24.Envelope

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

theorem group13Row0 : every (13-0) (screenBatch 13 0) = true := by decide +kernel

private theorem part1_12 : screenBatch 13 1 12 = true := by decide +kernel
private theorem part1_11 : screenBatch 13 1 11 = true := by decide +kernel
private theorem part1_10 : screenBatch 13 1 10 = true := by decide +kernel
private theorem part1_9 : screenBatch 13 1 9 = true := by decide +kernel
private theorem part1_8 : screenBatch 13 1 8 = true := by decide +kernel
private theorem part1_7 : screenBatch 13 1 7 = true := by decide +kernel
private theorem part1_6 : screenBatch 13 1 6 = true := by decide +kernel
private theorem part1_5 : screenBatch 13 1 5 = true := by decide +kernel
private theorem part1_4 : screenBatch 13 1 4 = true := by decide +kernel
private theorem part1_3 : screenBatch 13 1 3 = true := by decide +kernel
private theorem part1_2 : screenBatch 13 1 2 = true := by decide +kernel
private theorem part1_1 : screenBatch 13 1 1 = true := by decide +kernel
private theorem part1_0 : screenBatch 13 1 0 = true := by decide +kernel

theorem group13Row1 : every (13-1) (screenBatch 13 1) = true := by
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

private theorem part2_11 : screenBatch 13 2 11 = true := by decide +kernel
private theorem part2_10 : screenBatch 13 2 10 = true := by decide +kernel
private theorem part2_9 : screenBatch 13 2 9 = true := by decide +kernel
private theorem part2_8 : screenBatch 13 2 8 = true := by decide +kernel
private theorem part2_7 : screenBatch 13 2 7 = true := by decide +kernel
private theorem part2_6 : screenBatch 13 2 6 = true := by decide +kernel
private theorem part2_5 : screenBatch 13 2 5 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part2_4 : screenBatch 13 2 4 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part2_3 : screenBatch 13 2 3 = true := by decide +kernel
private theorem part2_2 : screenBatch 13 2 2 = true := by decide +kernel
private theorem part2_1 : screenBatch 13 2 1 = true := by decide +kernel
private theorem part2_0 : screenBatch 13 2 0 = true := by decide +kernel

theorem group13Row2 : every (13-2) (screenBatch 13 2) = true := by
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
