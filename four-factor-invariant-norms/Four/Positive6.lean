module

public import Four.Positive6Part0
public import Four.Positive6Part44
public import Four.Positive6Part88

@[expose] public section

namespace UI4.Small.Cert

theorem pos6 : bs6.all Block.ok = true := by
  change (
    [b6_0, b6_1, b6_2, b6_3, b6_4, b6_5, b6_6, b6_7, b6_8, b6_9,
     b6_10, b6_11, b6_12, b6_13, b6_14, b6_15, b6_16, b6_17, b6_18, b6_19,
     b6_20, b6_21, b6_22, b6_23, b6_24, b6_25, b6_26, b6_27, b6_28, b6_29,
     b6_30, b6_31, b6_32, b6_33, b6_34, b6_35, b6_36, b6_37, b6_38, b6_39,
     b6_40, b6_41, b6_42, b6_43] ++
    [b6_44, b6_45, b6_46, b6_47, b6_48, b6_49, b6_50, b6_51, b6_52, b6_53,
     b6_54, b6_55, b6_56, b6_57, b6_58, b6_59, b6_60, b6_61, b6_62, b6_63,
     b6_64, b6_65, b6_66, b6_67, b6_68, b6_69, b6_70, b6_71, b6_72, b6_73,
     b6_74, b6_75, b6_76, b6_77, b6_78, b6_79, b6_80, b6_81, b6_82, b6_83,
     b6_84, b6_85, b6_86, b6_87] ++
    [b6_88, b6_89, b6_90, b6_91]).all Block.ok = true
  simp only [List.all_append, part6_0, part6_44, part6_88, Bool.and_true]

end UI4.Small.Cert
