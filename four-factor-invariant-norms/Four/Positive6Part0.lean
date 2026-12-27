module

public import Four.CertData6

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p6_0 : b6_0.ok = true := by decide +kernel
private theorem p6_1 : b6_1.ok = true := by decide +kernel
private theorem p6_2 : b6_2.ok = true := by decide +kernel
private theorem p6_3 : b6_3.ok = true := by decide +kernel
private theorem p6_4 : b6_4.ok = true := by decide +kernel
private theorem p6_5 : b6_5.ok = true := by decide +kernel
private theorem p6_6 : b6_6.ok = true := by decide +kernel
private theorem p6_7 : b6_7.ok = true := by decide +kernel
private theorem p6_8 : b6_8.ok = true := by decide +kernel
private theorem p6_9 : b6_9.ok = true := by decide +kernel
private theorem p6_10 : b6_10.ok = true := by decide +kernel
private theorem p6_11 : b6_11.ok = true := by decide +kernel
private theorem p6_12 : b6_12.ok = true := by decide +kernel
private theorem p6_13 : b6_13.ok = true := by decide +kernel
private theorem p6_14 : b6_14.ok = true := by decide +kernel
private theorem p6_15 : b6_15.ok = true := by decide +kernel
private theorem p6_16 : b6_16.ok = true := by decide +kernel
private theorem p6_17 : b6_17.ok = true := by decide +kernel
private theorem p6_18 : b6_18.ok = true := by decide +kernel
private theorem p6_19 : b6_19.ok = true := by decide +kernel
private theorem p6_20 : b6_20.ok = true := by decide +kernel
private theorem p6_21 : b6_21.ok = true := by decide +kernel
private theorem p6_22 : b6_22.ok = true := by decide +kernel
private theorem p6_23 : b6_23.ok = true := by decide +kernel
private theorem p6_24 : b6_24.ok = true := by decide +kernel
private theorem p6_25 : b6_25.ok = true := by decide +kernel
private theorem p6_26 : b6_26.ok = true := by decide +kernel
private theorem p6_27 : b6_27.ok = true := by decide +kernel
private theorem p6_28 : b6_28.ok = true := by decide +kernel
private theorem p6_29 : b6_29.ok = true := by decide +kernel
private theorem p6_30 : b6_30.ok = true := by decide +kernel
private theorem p6_31 : b6_31.ok = true := by decide +kernel
private theorem p6_32 : b6_32.ok = true := by decide +kernel
private theorem p6_33 : b6_33.ok = true := by decide +kernel
private theorem p6_34 : b6_34.ok = true := by decide +kernel
private theorem p6_35 : b6_35.ok = true := by decide +kernel
private theorem p6_36 : b6_36.ok = true := by decide +kernel
private theorem p6_37 : b6_37.ok = true := by decide +kernel
private theorem p6_38 : b6_38.ok = true := by decide +kernel
private theorem p6_39 : b6_39.ok = true := by decide +kernel
private theorem p6_40 : b6_40.ok = true := by decide +kernel
private theorem p6_41 : b6_41.ok = true := by decide +kernel
private theorem p6_42 : b6_42.ok = true := by decide +kernel
private theorem p6_43 : b6_43.ok = true := by decide +kernel

theorem part6_0 :
    [b6_0, b6_1, b6_2, b6_3, b6_4, b6_5, b6_6, b6_7, b6_8, b6_9,
     b6_10, b6_11, b6_12, b6_13, b6_14, b6_15, b6_16, b6_17, b6_18, b6_19,
     b6_20, b6_21, b6_22, b6_23, b6_24, b6_25, b6_26, b6_27, b6_28, b6_29,
     b6_30, b6_31, b6_32, b6_33, b6_34, b6_35, b6_36, b6_37, b6_38, b6_39,
     b6_40, b6_41, b6_42, b6_43].all Block.ok = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    p6_0, p6_1, p6_2, p6_3, p6_4, p6_5, p6_6, p6_7, p6_8, p6_9,
    p6_10, p6_11, p6_12, p6_13, p6_14, p6_15, p6_16, p6_17, p6_18, p6_19,
    p6_20, p6_21, p6_22, p6_23, p6_24, p6_25, p6_26, p6_27, p6_28, p6_29,
    p6_30, p6_31, p6_32, p6_33, p6_34, p6_35, p6_36, p6_37, p6_38, p6_39,
    p6_40, p6_41, p6_42, p6_43]

end UI4.Small.Cert
