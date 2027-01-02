module

public import Green24.FourteenGroup3

@[expose] public section

namespace Green24

theorem test13 : screenedSize 13 = true := by
  unfold screenedSize
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row12,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row11,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row10,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row9,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row8,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row7,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row6,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row5,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row4,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row3,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row2,?_⟩
  refine (Bool.and_eq_true _ _).mpr ⟨group13Row1,?_⟩
  exact group13Row0

theorem base_fourteen : StrengthenedBelow 14 :=
  next_size (by decide : 4 ≤ 13) base_thirteen (screen_split (by decide) (by decide) test13)

theorem maximum_fourteen (n : Nat) (hn : 1 ≤ n) (h : n ≤ 14) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_fourteen) hn

end Green24
