module

public import Green24.Parity4

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem part4_10 : screenBatch 14 4 10 = true := by decide +kernel
private theorem part4_9 : screenBatch 14 4 9 = true := by decide +kernel
private theorem part4_8 : screenBatch 14 4 8 = true := by decide +kernel
private theorem part4_7 : screenBatch 14 4 7 = true := by decide +kernel
private theorem part4_6 : screenBatch 14 4 6 = true := by decide +kernel
private theorem parity0 : every 5 (screenPair 14 4 5 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem parity1 : every 5 (screenPair 14 4 5 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem parity2 : every 5 (screenPair 14 4 5 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem part4_5 : screenBatch 14 4 5 = true := by
  unfold screenBatch
  refine (Bool.and_eq_true _ _).mpr ⟨size14parity4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨size14parity3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨parity2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨parity1,?_⟩
  exact parity0

private theorem part4_4 : screenBatch 14 4 4 = true := by
  simp only [screenBatch, every, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private theorem part4_3 : screenBatch 14 4 3 = true := by decide +kernel
private theorem part4_2 : screenBatch 14 4 2 = true := by decide +kernel
private theorem part4_1 : screenBatch 14 4 1 = true := by decide +kernel
private theorem part4_0 : screenBatch 14 4 0 = true := by decide +kernel

theorem group14Row4 : every (14-4) (screenBatch 14 4) = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨part4_10,?_⟩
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
