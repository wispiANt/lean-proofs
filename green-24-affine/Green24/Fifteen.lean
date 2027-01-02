module

public import Green24.FifteenGroup3

@[expose] public section

namespace Green24

theorem test14 : screenedSize 14 = true := by
  unfold screenedSize
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row13,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row12,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row11,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group14Row1,?_⟩
  exact group14Row0

theorem base_fifteen : StrengthenedBelow 15 :=
  next_size (by decide : 4 ≤ 14) base_fourteen (screen_split (by decide) (by decide) test14)

theorem maximum_fifteen (n : Nat) (hn : 1 ≤ n) (h : n ≤ 15) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_fifteen) hn

end Green24
