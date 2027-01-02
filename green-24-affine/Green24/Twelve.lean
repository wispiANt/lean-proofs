module

public import Green24.Eleven
public import Green24.Histogram

@[expose] public section

namespace Green24

private def batchOf (m i j x y : Nat) :=
  let a := Cell.mk x 0 (i-x)
  let b := Cell.mk y 0 (j-y)
  coarseRow (m-i-j) fun c =>
    if a.key ≤ b.key ∧ b.key ≤ c.key then histRows m a b c else true

set_option Elab.async false
set_option maxHeartbeats 60000000

private theorem check0 : every (11-0) (histBatch 11 0) = true := by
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
  decide +kernel

private theorem check1 : every (11-1) (histBatch 11 1) = true := by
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

private theorem slice2_3_0 : every 3 (batchOf 11 2 3 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_3_1 : every 3 (batchOf 11 2 3 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_3_2 : every 3 (batchOf 11 2 3 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part2_3 : histBatch 11 2 3 = true := by
  change every 2 (fun x => every 3 (batchOf 11 2 3 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_3_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_3_1,?_⟩
  exact slice2_3_0

private theorem slice2_4_0 : every 4 (batchOf 11 2 4 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_4_1 : every 4 (batchOf 11 2 4 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_4_2 : every 4 (batchOf 11 2 4 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part2_4 : histBatch 11 2 4 = true := by
  change every 2 (fun x => every 4 (batchOf 11 2 4 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_4_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_4_1,?_⟩
  exact slice2_4_0

private theorem slice2_5_0 : every 5 (batchOf 11 2 5 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_5_1 : every 5 (batchOf 11 2 5 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice2_5_2 : every 5 (batchOf 11 2 5 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part2_5 : histBatch 11 2 5 = true := by
  change every 2 (fun x => every 5 (batchOf 11 2 5 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_5_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice2_5_1,?_⟩
  exact slice2_5_0

private theorem check2 : every (11-2) (histBatch 11 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  exact part2_5
  exact part2_4
  exact part2_3
  decide +kernel
  decide +kernel
  decide +kernel

private theorem slice3_3_0 : every 3 (batchOf 11 3 3 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_3_1 : every 3 (batchOf 11 3 3 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_3_2 : every 3 (batchOf 11 3 3 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_3_3 : every 3 (batchOf 11 3 3 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part3_3 : histBatch 11 3 3 = true := by
  change every 3 (fun x => every 3 (batchOf 11 3 3 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_3_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_3_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_3_1,?_⟩
  exact slice3_3_0

private theorem slice3_4_0 : every 4 (batchOf 11 3 4 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_4_1 : every 4 (batchOf 11 3 4 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_4_2 : every 4 (batchOf 11 3 4 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice3_4_3 : every 4 (batchOf 11 3 4 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part3_4 : histBatch 11 3 4 = true := by
  change every 3 (fun x => every 4 (batchOf 11 3 4 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_4_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_4_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice3_4_1,?_⟩
  exact slice3_4_0

private theorem check3 : every (11-3) (histBatch 11 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  exact part3_4
  exact part3_3
  decide +kernel
  decide +kernel
  decide +kernel

private theorem slice4_3_0 : every 3 (batchOf 11 4 3 0) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice4_3_1 : every 3 (batchOf 11 4 3 1) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice4_3_2 : every 3 (batchOf 11 4 3 2) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice4_3_3 : every 3 (batchOf 11 4 3 3) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem slice4_3_4 : every 3 (batchOf 11 4 3 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem part4_3 : histBatch 11 4 3 = true := by
  change every 4 (fun x => every 3 (batchOf 11 4 3 x)) = true
  refine (Bool.and_eq_true _ _).mpr ⟨slice4_3_4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice4_3_3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice4_3_2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨slice4_3_1,?_⟩
  exact slice4_3_0

private theorem check4 : every (11-4) (histBatch 11 4) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  exact part4_3
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check5 : every (11-5) (histBatch 11 5) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check6 : every (11-6) (histBatch 11 6) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check7 : every (11-7) (histBatch 11 7) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check8 : every (11-8) (histBatch 11 8) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check9 : every (11-9) (histBatch 11 9) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel
  decide +kernel

private theorem check10 : every (11-10) (histBatch 11 10) = true := by
  simp only [every,Bool.and_eq_true]
  repeat' apply And.intro
  decide +kernel
  decide +kernel

private theorem check11 : every (11-11) (histBatch 11 11) = true := by
  simp only [Nat.sub_self,every]
  repeat' apply And.intro
  decide +kernel

theorem test11 : histScreen 11 = true := by
  unfold histScreen
  refine (Bool.and_eq_true _ _).mpr ⟨check11,?_⟩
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

theorem base_twelve : StrengthenedBelow 12 :=
  next_size (by decide : 4 ≤ 11) base_eleven (split_of_hist (by decide) test11)

theorem maximum_twelve (n : Nat) (hn : 1 ≤ n) (h : n ≤ 12) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_twelve) hn

end Green24
