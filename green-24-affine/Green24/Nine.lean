module

public import Green24.Refine

@[expose] public section

namespace Green24

set_option maxHeartbeats 24000000 in
theorem test8 : screened 8 = true := by
  simp only [screened, every, Bool.and_eq_true, Nat.reduceSub]
  repeat' apply And.intro
  all_goals decide +kernel

theorem base_nine : StrengthenedBelow 9 :=
  next_size (by decide : 4 ≤ 8) base_eight (split_of_screen (by decide) test8)

theorem maximum_nine (n : Nat) (hn : 1 ≤ n) (h : n ≤ 9) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_nine) hn

end Green24
