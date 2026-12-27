module

public import Four.CertData7

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p7_0 : b7_0.ok = true := by decide +kernel
private theorem p7_1 : b7_1.ok = true := by decide +kernel
private theorem p7_2 : b7_2.ok = true := by decide +kernel
private theorem p7_3 : b7_3.ok = true := by decide +kernel
private theorem p7_4 : b7_4.ok = true := by decide +kernel
private theorem p7_5 : b7_5.ok = true := by decide +kernel
private theorem p7_6 : b7_6.ok = true := by decide +kernel
private theorem p7_7 : b7_7.ok = true := by decide +kernel
private theorem p7_8 : b7_8.ok = true := by decide +kernel
private theorem p7_9 : b7_9.ok = true := by decide +kernel
private theorem p7_10 : b7_10.ok = true := by decide +kernel
private theorem p7_11 : b7_11.ok = true := by decide +kernel
private theorem p7_12 : b7_12.ok = true := by decide +kernel
private theorem p7_13 : b7_13.ok = true := by decide +kernel
private theorem p7_14 : b7_14.ok = true := by decide +kernel
private theorem p7_15 : b7_15.ok = true := by decide +kernel
private theorem p7_16 : b7_16.ok = true := by decide +kernel
private theorem p7_17 : b7_17.ok = true := by decide +kernel
private theorem p7_18 : b7_18.ok = true := by decide +kernel
private theorem p7_19 : b7_19.ok = true := by decide +kernel
private theorem p7_20 : b7_20.ok = true := by decide +kernel
private theorem p7_21 : b7_21.ok = true := by decide +kernel
private theorem p7_22 : b7_22.ok = true := by decide +kernel

theorem part7_0 :
    [b7_0, b7_1, b7_2, b7_3, b7_4, b7_5, b7_6, b7_7, b7_8, b7_9,
     b7_10, b7_11, b7_12, b7_13, b7_14, b7_15, b7_16, b7_17, b7_18, b7_19,
     b7_20, b7_21, b7_22].all Block.ok = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    p7_0, p7_1, p7_2, p7_3, p7_4, p7_5, p7_6, p7_7, p7_8, p7_9,
    p7_10, p7_11, p7_12, p7_13, p7_14, p7_15, p7_16, p7_17, p7_18, p7_19,
    p7_20, p7_21, p7_22]

end UI4.Small.Cert
