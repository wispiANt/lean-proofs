module

public import Green24.Fast
public import Green24.Nine

@[expose] public section

namespace Green24

set_option Elab.async false
set_option maxHeartbeats 40000000

private theorem check0 : every (9-0) (tightBatch 9 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check1 : every (9-1) (tightBatch 9 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check2 : every (9-2) (tightBatch 9 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check3 : every (9-3) (tightBatch 9 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check4 : every (9-4) (tightBatch 9 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check5 : every (9-5) (tightBatch 9 5) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check6 : every (9-6) (tightBatch 9 6) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check7 : every (9-7) (tightBatch 9 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check8 : every (9-8) (tightBatch 9 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

private theorem check9 : every (9-9) (tightBatch 9 9) = true := by
  simp only [Nat.sub_self,every]
  repeat' apply And.intro
  all_goals apply batch_sound (by decide : 3 ≤ 9)
  all_goals decide +kernel

theorem test9 : tightScreen 9 = true := by
  unfold tightScreen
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

theorem base_ten : StrengthenedBelow 10 :=
  next_size (by decide : 4 ≤ 9) base_nine (split_of_tight (by decide) test9)

theorem maximum_ten (n : Nat) (hn : 1 ≤ n) (h : n ≤ 10) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_ten) hn

end Green24
