module

public import Green24.FourteenGroup0

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem part3_10 : screenBatch 13 3 10 = true := by decide +kernel
private theorem part3_9 : screenBatch 13 3 9 = true := by decide +kernel
private theorem part3_8 : screenBatch 13 3 8 = true := by decide +kernel
private theorem part3_7 : screenBatch 13 3 7 = true := by decide +kernel
private theorem part3_6 : screenBatch 13 3 6 = true := by decide +kernel
private theorem part3_5 : screenBatch 13 3 5 = true := by decide +kernel
private theorem part3_4 : screenBatch 13 3 4 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part3_3 : screenBatch 13 3 3 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part3_2 : screenBatch 13 3 2 = true := by decide +kernel
private theorem part3_1 : screenBatch 13 3 1 = true := by decide +kernel
private theorem part3_0 : screenBatch 13 3 0 = true := by decide +kernel

theorem group13Row3 : every (13-3) (screenBatch 13 3) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part3_10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part3_1,?_⟩
  exact part3_0

end Green24
