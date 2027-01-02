module

public import Green24.Finite

@[expose] public section

namespace Green24

set_option maxHeartbeats 24000000 in
theorem test7 : profiles 7 (orderedTest 7) = true := by
  simp only [profiles, every, Bool.and_eq_true, Nat.reduceSub]
  repeat' apply And.intro
  all_goals decide +kernel

end Green24
