module

public import Green24.Twelve
public import Green24.Envelope

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem row0 : every (12-0) (screenBatch 12 0) = true := by decide +kernel

private theorem row1 : every (12-1) (screenBatch 12 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row2 : every (12-2) (screenBatch 12 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row3 : every (12-3) (screenBatch 12 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row4 : every (12-4) (screenBatch 12 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row5 : every (12-5) (screenBatch 12 5) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row6 : every (12-6) (screenBatch 12 6) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row7 : every (12-7) (screenBatch 12 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row8 : every (12-8) (screenBatch 12 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row9 : every (12-9) (screenBatch 12 9) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row10 : every (12-10) (screenBatch 12 10) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem row11 : every (12-11) (screenBatch 12 11) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem test12 : screenedSize 12 = true := by
  unfold screenedSize
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row11,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨row1,?_⟩
  exact row0

theorem base_thirteen : StrengthenedBelow 13 :=
  next_size (by decide : 4 ≤ 12) base_twelve (screen_split (by decide) (by decide) test12)

theorem maximum_thirteen (n : Nat) (hn : 1 ≤ n) (h : n ≤ 13) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_thirteen) hn

end Green24
