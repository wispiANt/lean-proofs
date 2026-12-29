module

public import Myers.PaymentDirection

@[expose] public section

namespace Myers.Payment
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem check_one : Word.search 1 1 (Word.maxSize 1) 1 (terminal 1) = true := by
  decide +kernel
end Myers.Payment
