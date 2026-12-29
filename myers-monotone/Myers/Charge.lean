module

public import Myers.ChargeH3
public import Myers.ChargeH4
public import Myers.ChargeH5
public import Myers.ChargeH6
public import Myers.ChargeH7
public import Myers.ChargeH8
public import Myers.ChargeH9
public import Myers.ChargeH10
public import Myers.ChargeH11
public import Myers.ChargeH12

@[expose] public section

namespace Myers.Payment
open Charge

/-- The local charge bound for the remaining exceptional parameters. -/
theorem local_large (h : ℕ) (hlo : 3 ≤ h) (hhi : h ≤ 12) : Certificate h := by
  interval_cases h
  · exact H3.valid
  · exact H4.valid
  · exact H5.valid
  · exact H6.valid
  · exact H7.valid
  · exact H8.valid
  · exact H9.valid
  · exact H10.valid
  · exact H11.valid
  · exact H12.valid

end Myers.Payment
