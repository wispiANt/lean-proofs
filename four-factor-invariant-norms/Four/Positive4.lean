module

public import Four.CertData4

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p4_0 : b4_0.ok = true := by decide +kernel
private theorem p4_1 : b4_1.ok = true := by decide +kernel
private theorem p4_2 : b4_2.ok = true := by decide +kernel
private theorem p4_3 : b4_3.ok = true := by decide +kernel
private theorem p4_4 : b4_4.ok = true := by decide +kernel
private theorem p4_5 : b4_5.ok = true := by decide +kernel
private theorem p4_6 : b4_6.ok = true := by decide +kernel
private theorem p4_7 : b4_7.ok = true := by decide +kernel
private theorem p4_8 : b4_8.ok = true := by decide +kernel
private theorem p4_9 : b4_9.ok = true := by decide +kernel
private theorem p4_10 : b4_10.ok = true := by decide +kernel
private theorem p4_11 : b4_11.ok = true := by decide +kernel
private theorem p4_12 : b4_12.ok = true := by decide +kernel
private theorem p4_13 : b4_13.ok = true := by decide +kernel
private theorem p4_14 : b4_14.ok = true := by decide +kernel
private theorem p4_15 : b4_15.ok = true := by decide +kernel
private theorem p4_16 : b4_16.ok = true := by decide +kernel
private theorem p4_17 : b4_17.ok = true := by decide +kernel
private theorem p4_18 : b4_18.ok = true := by decide +kernel
private theorem p4_19 : b4_19.ok = true := by decide +kernel
private theorem p4_20 : b4_20.ok = true := by decide +kernel
private theorem p4_21 : b4_21.ok = true := by decide +kernel
private theorem p4_22 : b4_22.ok = true := by decide +kernel
private theorem p4_23 : b4_23.ok = true := by decide +kernel
private theorem p4_24 : b4_24.ok = true := by decide +kernel
private theorem p4_25 : b4_25.ok = true := by decide +kernel
private theorem p4_26 : b4_26.ok = true := by decide +kernel
private theorem p4_27 : b4_27.ok = true := by decide +kernel
private theorem p4_28 : b4_28.ok = true := by decide +kernel
private theorem p4_29 : b4_29.ok = true := by decide +kernel
private theorem p4_30 : b4_30.ok = true := by decide +kernel
private theorem p4_31 : b4_31.ok = true := by decide +kernel
private theorem p4_32 : b4_32.ok = true := by decide +kernel
private theorem p4_33 : b4_33.ok = true := by decide +kernel
private theorem p4_34 : b4_34.ok = true := by decide +kernel
private theorem p4_35 : b4_35.ok = true := by decide +kernel
private theorem p4_36 : b4_36.ok = true := by decide +kernel
private theorem p4_37 : b4_37.ok = true := by decide +kernel
private theorem p4_38 : b4_38.ok = true := by decide +kernel
private theorem p4_39 : b4_39.ok = true := by decide +kernel
private theorem p4_40 : b4_40.ok = true := by decide +kernel
private theorem p4_41 : b4_41.ok = true := by decide +kernel
private theorem p4_42 : b4_42.ok = true := by decide +kernel
private theorem p4_43 : b4_43.ok = true := by decide +kernel
private theorem p4_44 : b4_44.ok = true := by decide +kernel
private theorem p4_45 : b4_45.ok = true := by decide +kernel

theorem pos4 : bs4.all Block.ok = true := by
  simp only [bs4, List.all_cons, List.all_nil, Bool.and_true,
    p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6, p4_7, p4_8, p4_9,
    p4_10, p4_11, p4_12, p4_13, p4_14, p4_15, p4_16, p4_17, p4_18, p4_19,
    p4_20, p4_21, p4_22, p4_23, p4_24, p4_25, p4_26, p4_27, p4_28, p4_29,
    p4_30, p4_31, p4_32, p4_33, p4_34, p4_35, p4_36, p4_37, p4_38, p4_39,
    p4_40, p4_41, p4_42, p4_43, p4_44, p4_45]

end UI4.Small.Cert
