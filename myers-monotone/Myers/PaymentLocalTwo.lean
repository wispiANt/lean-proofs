module

public import Myers.PaymentCertificate

@[expose] public section

namespace Myers.Payment

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem local_two : Certificate 2 := by
  unfold Certificate Limits estimate clipped charge defect raw
  decide +kernel

end Myers.Payment
