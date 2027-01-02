module

public import Green24.Ten
public import Green24.Combined

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem check0 : every (10-0) (comboBatch 10 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check1 : every (10-1) (comboBatch 10 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem part2_3 : comboBatch 10 2 3 = true := by
  unfold comboBatch
  rw [coarseRow]
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem part2_4 : comboBatch 10 2 4 = true := by
  unfold comboBatch
  rw [coarseRow]
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem check2 : every (10-2) (comboBatch 10 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  exact part2_4
  exact part2_3
  decide +kernel
  decide +kernel
  decide +kernel

private theorem part3_3 : comboBatch 10 3 3 = true := by
  unfold comboBatch
  rw [coarseRow]
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

private theorem check3 : every (10-3) (comboBatch 10 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  exact part3_3
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check4 : every (10-4) (comboBatch 10 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check5 : every (10-5) (comboBatch 10 5) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check6 : every (10-6) (comboBatch 10 6) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check7 : every (10-7) (comboBatch 10 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check8 : every (10-8) (comboBatch 10 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check9 : every (10-9) (comboBatch 10 9) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel

private theorem check10 : every (10-10) (comboBatch 10 10) = true := by
  simp only [Nat.sub_self,every]
  repeat' apply And.intro
  decide +kernel

theorem test10 : comboScreen 10 = true := by
  unfold comboScreen
  refine (Bool.and_eq_true _ _).mpr ⟨check10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨check1,?_⟩
  exact check0

theorem base_eleven : StrengthenedBelow 11 :=
  next_size (by decide : 4 ≤ 10) base_ten (split_of_combo (by decide) test10)

theorem maximum_eleven (n : Nat) (hn : 1 ≤ n) (h : n ≤ 11) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_eleven) hn

end Green24
