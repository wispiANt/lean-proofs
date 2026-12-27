module

public import Four.CertData5

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p5_0 : b5_0.ok = true := by decide +kernel
private theorem p5_1 : b5_1.ok = true := by decide +kernel
private theorem p5_2 : b5_2.ok = true := by decide +kernel
private theorem p5_3 : b5_3.ok = true := by decide +kernel
private theorem p5_4 : b5_4.ok = true := by decide +kernel
private theorem p5_5 : b5_5.ok = true := by decide +kernel
private theorem p5_6 : b5_6.ok = true := by decide +kernel
private theorem p5_7 : b5_7.ok = true := by decide +kernel
private theorem p5_8 : b5_8.ok = true := by decide +kernel
private theorem p5_9 : b5_9.ok = true := by decide +kernel
private theorem p5_10 : b5_10.ok = true := by decide +kernel
private theorem p5_11 : b5_11.ok = true := by decide +kernel
private theorem p5_12 : b5_12.ok = true := by decide +kernel
private theorem p5_13 : b5_13.ok = true := by decide +kernel
private theorem p5_14 : b5_14.ok = true := by decide +kernel
private theorem p5_15 : b5_15.ok = true := by decide +kernel
private theorem p5_16 : b5_16.ok = true := by decide +kernel
private theorem p5_17 : b5_17.ok = true := by decide +kernel
private theorem p5_18 : b5_18.ok = true := by decide +kernel
private theorem p5_19 : b5_19.ok = true := by decide +kernel
private theorem p5_20 : b5_20.ok = true := by decide +kernel
private theorem p5_21 : b5_21.ok = true := by decide +kernel
private theorem p5_22 : b5_22.ok = true := by decide +kernel
private theorem p5_23 : b5_23.ok = true := by decide +kernel
private theorem p5_24 : b5_24.ok = true := by decide +kernel
private theorem p5_25 : b5_25.ok = true := by decide +kernel
private theorem p5_26 : b5_26.ok = true := by decide +kernel
private theorem p5_27 : b5_27.ok = true := by decide +kernel
private theorem p5_28 : b5_28.ok = true := by decide +kernel
private theorem p5_29 : b5_29.ok = true := by decide +kernel
private theorem p5_30 : b5_30.ok = true := by decide +kernel
private theorem p5_31 : b5_31.ok = true := by decide +kernel
private theorem p5_32 : b5_32.ok = true := by decide +kernel
private theorem p5_33 : b5_33.ok = true := by decide +kernel
private theorem p5_34 : b5_34.ok = true := by decide +kernel
private theorem p5_35 : b5_35.ok = true := by decide +kernel
private theorem p5_36 : b5_36.ok = true := by decide +kernel
private theorem p5_37 : b5_37.ok = true := by decide +kernel
private theorem p5_38 : b5_38.ok = true := by decide +kernel
private theorem p5_39 : b5_39.ok = true := by decide +kernel
private theorem p5_40 : b5_40.ok = true := by decide +kernel
private theorem p5_41 : b5_41.ok = true := by decide +kernel
private theorem p5_42 : b5_42.ok = true := by decide +kernel
private theorem p5_43 : b5_43.ok = true := by decide +kernel
private theorem p5_44 : b5_44.ok = true := by decide +kernel
private theorem p5_45 : b5_45.ok = true := by decide +kernel

theorem pos5 : bs5.all Block.ok = true := by
  simp only [bs5, List.all_cons, List.all_nil, Bool.and_true,
    p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9,
    p5_10, p5_11, p5_12, p5_13, p5_14, p5_15, p5_16, p5_17, p5_18, p5_19,
    p5_20, p5_21, p5_22, p5_23, p5_24, p5_25, p5_26, p5_27, p5_28, p5_29,
    p5_30, p5_31, p5_32, p5_33, p5_34, p5_35, p5_36, p5_37, p5_38, p5_39,
    p5_40, p5_41, p5_42, p5_43, p5_44, p5_45]

end UI4.Small.Cert
