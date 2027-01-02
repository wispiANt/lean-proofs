module

public import Green24.FifteenGroup2

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem part5_9 : screenBatch 14 5 9 = true := by decide +kernel
private theorem part5_8 : screenBatch 14 5 8 = true := by decide +kernel
private theorem part5_7 : screenBatch 14 5 7 = true := by decide +kernel
private theorem part5_6 : screenBatch 14 5 6 = true := by decide +kernel
private theorem part5_5 : screenBatch 14 5 5 = true := by decide +kernel
private theorem part5_4 : screenBatch 14 5 4 = true := by decide +kernel
private theorem part5_3 : screenBatch 14 5 3 = true := by decide +kernel
private theorem part5_2 : screenBatch 14 5 2 = true := by decide +kernel
private theorem part5_1 : screenBatch 14 5 1 = true := by decide +kernel
private theorem part5_0 : screenBatch 14 5 0 = true := by decide +kernel

theorem group14Row5 : every (14-5) (screenBatch 14 5) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part5_9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_1,?_⟩
  exact part5_0

private theorem part6_8 : screenBatch 14 6 8 = true := by decide +kernel
private theorem part6_7 : screenBatch 14 6 7 = true := by decide +kernel
private theorem part6_6 : screenBatch 14 6 6 = true := by decide +kernel
private theorem part6_5 : screenBatch 14 6 5 = true := by decide +kernel
private theorem part6_4 : screenBatch 14 6 4 = true := by decide +kernel
private theorem part6_3 : screenBatch 14 6 3 = true := by decide +kernel
private theorem part6_2 : screenBatch 14 6 2 = true := by decide +kernel
private theorem part6_1 : screenBatch 14 6 1 = true := by decide +kernel
private theorem part6_0 : screenBatch 14 6 0 = true := by decide +kernel

theorem group14Row6 : every (14-6) (screenBatch 14 6) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part6_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_1,?_⟩
  exact part6_0

theorem group14Row7 : every (14-7) (screenBatch 14 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row8 : every (14-8) (screenBatch 14 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row9 : every (14-9) (screenBatch 14 9) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row10 : every (14-10) (screenBatch 14 10) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row11 : every (14-11) (screenBatch 14 11) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row12 : every (14-12) (screenBatch 14 12) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group14Row13 : every (14-13) (screenBatch 14 13) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

end Green24
