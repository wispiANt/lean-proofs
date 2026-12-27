module

public import Four.CertData7

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p7_23 : b7_23.ok = true := by decide +kernel
private theorem p7_24 : b7_24.ok = true := by decide +kernel
private theorem p7_25 : b7_25.ok = true := by decide +kernel
private theorem p7_26 : b7_26.ok = true := by decide +kernel
private theorem p7_27 : b7_27.ok = true := by decide +kernel
private theorem p7_28 : b7_28.ok = true := by decide +kernel
private theorem p7_29 : b7_29.ok = true := by decide +kernel
private theorem p7_30 : b7_30.ok = true := by decide +kernel
private theorem p7_31 : b7_31.ok = true := by decide +kernel
private theorem p7_32 : b7_32.ok = true := by decide +kernel
private theorem p7_33 : b7_33.ok = true := by decide +kernel
private theorem p7_34 : b7_34.ok = true := by decide +kernel
private theorem p7_35 : b7_35.ok = true := by decide +kernel
private theorem p7_36 : b7_36.ok = true := by decide +kernel
private theorem p7_37 : b7_37.ok = true := by decide +kernel
private theorem p7_38 : b7_38.ok = true := by decide +kernel
private theorem p7_39 : b7_39.ok = true := by decide +kernel
private theorem p7_40 : b7_40.ok = true := by decide +kernel
private theorem p7_41 : b7_41.ok = true := by decide +kernel
private theorem p7_42 : b7_42.ok = true := by decide +kernel
private theorem p7_43 : b7_43.ok = true := by decide +kernel
private theorem p7_44 : b7_44.ok = true := by decide +kernel
private theorem p7_45 : b7_45.ok = true := by decide +kernel

theorem part7_23 :
    [b7_23, b7_24, b7_25, b7_26, b7_27, b7_28, b7_29, b7_30, b7_31, b7_32,
     b7_33, b7_34, b7_35, b7_36, b7_37, b7_38, b7_39, b7_40, b7_41, b7_42,
     b7_43, b7_44, b7_45].all Block.ok = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    p7_23, p7_24, p7_25, p7_26, p7_27, p7_28, p7_29, p7_30, p7_31, p7_32,
    p7_33, p7_34, p7_35, p7_36, p7_37, p7_38, p7_39, p7_40, p7_41, p7_42,
    p7_43, p7_44, p7_45]

end UI4.Small.Cert
