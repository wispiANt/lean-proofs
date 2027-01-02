module

public import Green24.FourteenGroup2

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem part5_8 : screenBatch 13 5 8 = true := by decide +kernel
private theorem part5_7 : screenBatch 13 5 7 = true := by decide +kernel
private theorem part5_6 : screenBatch 13 5 6 = true := by decide +kernel
private theorem part5_5 : screenBatch 13 5 5 = true := by decide +kernel
private theorem part5_4 : screenBatch 13 5 4 = true := by decide +kernel
private theorem part5_3 : screenBatch 13 5 3 = true := by decide +kernel
private theorem part5_2 : screenBatch 13 5 2 = true := by decide +kernel
private theorem part5_1 : screenBatch 13 5 1 = true := by decide +kernel
private theorem part5_0 : screenBatch 13 5 0 = true := by decide +kernel

theorem group13Row5 : every (13-5) (screenBatch 13 5) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part5_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part5_1,?_⟩
  exact part5_0

private theorem part6_7 : screenBatch 13 6 7 = true := by decide +kernel
private theorem part6_6 : screenBatch 13 6 6 = true := by decide +kernel
private theorem part6_5 : screenBatch 13 6 5 = true := by decide +kernel
private theorem part6_4 : screenBatch 13 6 4 = true := by decide +kernel
private theorem part6_3 : screenBatch 13 6 3 = true := by decide +kernel
private theorem part6_2 : screenBatch 13 6 2 = true := by decide +kernel
private theorem part6_1 : screenBatch 13 6 1 = true := by decide +kernel
private theorem part6_0 : screenBatch 13 6 0 = true := by decide +kernel

theorem group13Row6 : every (13-6) (screenBatch 13 6) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part6_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part6_1,?_⟩
  exact part6_0

theorem group13Row7 : every (13-7) (screenBatch 13 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group13Row8 : every (13-8) (screenBatch 13 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group13Row9 : every (13-9) (screenBatch 13 9) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group13Row10 : every (13-10) (screenBatch 13 10) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group13Row11 : every (13-11) (screenBatch 13 11) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem group13Row12 : every (13-12) (screenBatch 13 12) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

end Green24
