module

public import Green24.FourteenGroup1

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem part4_9 : screenBatch 13 4 9 = true := by decide +kernel
private theorem part4_8 : screenBatch 13 4 8 = true := by decide +kernel
private theorem part4_7 : screenBatch 13 4 7 = true := by decide +kernel
private theorem part4_6 : screenBatch 13 4 6 = true := by decide +kernel
private theorem part4_5 : screenBatch 13 4 5 = true := by decide +kernel
private theorem part4_4 : screenBatch 13 4 4 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part4_3 : screenBatch 13 4 3 = true := by decide +kernel
private theorem part4_2 : screenBatch 13 4 2 = true := by decide +kernel
private theorem part4_1 : screenBatch 13 4 1 = true := by decide +kernel
private theorem part4_0 : screenBatch 13 4 0 = true := by decide +kernel

theorem group13Row4 : every (13-4) (screenBatch 13 4) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part4_9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨part4_1,?_⟩
  exact part4_0

end Green24
