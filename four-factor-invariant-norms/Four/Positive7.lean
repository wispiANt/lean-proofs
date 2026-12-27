module

public import Four.Positive7Part0
public import Four.Positive7Part23

@[expose] public section

namespace UI4.Small.Cert

theorem pos7 : bs7.all Block.ok = true := by
  change (
    [b7_0, b7_1, b7_2, b7_3, b7_4, b7_5, b7_6, b7_7, b7_8, b7_9,
     b7_10, b7_11, b7_12, b7_13, b7_14, b7_15, b7_16, b7_17, b7_18, b7_19,
     b7_20, b7_21, b7_22] ++
    [b7_23, b7_24, b7_25, b7_26, b7_27, b7_28, b7_29, b7_30, b7_31, b7_32,
     b7_33, b7_34, b7_35, b7_36, b7_37, b7_38, b7_39, b7_40, b7_41, b7_42,
     b7_43, b7_44, b7_45]).all Block.ok = true
  simp only [List.all_append, part7_0, part7_23, Bool.and_true]

end UI4.Small.Cert
