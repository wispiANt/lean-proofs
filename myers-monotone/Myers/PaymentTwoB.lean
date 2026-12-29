module

public import Myers.PaymentSplit

@[expose] public section

namespace Myers.Payment
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem two_B : ((roots.drop 15).take 5).all (subtree 2 2 2 (terminal 2)) = true := by
  decide +kernel
end Myers.Payment
