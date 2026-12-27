module

public import Four.CertData6

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p6_44 : b6_44.ok = true := by decide +kernel
private theorem p6_45 : b6_45.ok = true := by decide +kernel
private theorem p6_46 : b6_46.ok = true := by decide +kernel
private theorem p6_47 : b6_47.ok = true := by decide +kernel
private theorem p6_48 : b6_48.ok = true := by decide +kernel
private theorem p6_49 : b6_49.ok = true := by decide +kernel
private theorem p6_50 : b6_50.ok = true := by decide +kernel
private theorem p6_51 : b6_51.ok = true := by decide +kernel
private theorem p6_52 : b6_52.ok = true := by decide +kernel
private theorem p6_53 : b6_53.ok = true := by decide +kernel
private theorem p6_54 : b6_54.ok = true := by decide +kernel
private theorem p6_55 : b6_55.ok = true := by decide +kernel
private theorem p6_56 : b6_56.ok = true := by decide +kernel
private theorem p6_57 : b6_57.ok = true := by decide +kernel
private theorem p6_58 : b6_58.ok = true := by decide +kernel
private theorem p6_59 : b6_59.ok = true := by decide +kernel
private theorem p6_60 : b6_60.ok = true := by decide +kernel
private theorem p6_61 : b6_61.ok = true := by decide +kernel
private theorem p6_62 : b6_62.ok = true := by decide +kernel
private theorem p6_63 : b6_63.ok = true := by decide +kernel
private theorem p6_64 : b6_64.ok = true := by decide +kernel
private theorem p6_65 : b6_65.ok = true := by decide +kernel
private theorem p6_66 : b6_66.ok = true := by decide +kernel
private theorem p6_67 : b6_67.ok = true := by decide +kernel
private theorem p6_68 : b6_68.ok = true := by decide +kernel
private theorem p6_69 : b6_69.ok = true := by decide +kernel
private theorem p6_70 : b6_70.ok = true := by decide +kernel
private theorem p6_71 : b6_71.ok = true := by decide +kernel
private theorem p6_72 : b6_72.ok = true := by decide +kernel
private theorem p6_73 : b6_73.ok = true := by decide +kernel
private theorem p6_74 : b6_74.ok = true := by decide +kernel
private theorem p6_75 : b6_75.ok = true := by decide +kernel
private theorem p6_76 : b6_76.ok = true := by decide +kernel
private theorem p6_77 : b6_77.ok = true := by decide +kernel
private theorem p6_78 : b6_78.ok = true := by decide +kernel
private theorem p6_79 : b6_79.ok = true := by decide +kernel
private theorem p6_80 : b6_80.ok = true := by decide +kernel
private theorem p6_81 : b6_81.ok = true := by decide +kernel
private theorem p6_82 : b6_82.ok = true := by decide +kernel
private theorem p6_83 : b6_83.ok = true := by decide +kernel
private theorem p6_84 : b6_84.ok = true := by decide +kernel
private theorem p6_85 : b6_85.ok = true := by decide +kernel
private theorem p6_86 : b6_86.ok = true := by decide +kernel
private theorem p6_87 : b6_87.ok = true := by decide +kernel

theorem part6_44 :
    [b6_44, b6_45, b6_46, b6_47, b6_48, b6_49, b6_50, b6_51, b6_52, b6_53,
     b6_54, b6_55, b6_56, b6_57, b6_58, b6_59, b6_60, b6_61, b6_62, b6_63,
     b6_64, b6_65, b6_66, b6_67, b6_68, b6_69, b6_70, b6_71, b6_72, b6_73,
     b6_74, b6_75, b6_76, b6_77, b6_78, b6_79, b6_80, b6_81, b6_82, b6_83,
     b6_84, b6_85, b6_86, b6_87].all Block.ok = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    p6_44, p6_45, p6_46, p6_47, p6_48, p6_49, p6_50, p6_51, p6_52, p6_53,
    p6_54, p6_55, p6_56, p6_57, p6_58, p6_59, p6_60, p6_61, p6_62, p6_63,
    p6_64, p6_65, p6_66, p6_67, p6_68, p6_69, p6_70, p6_71, p6_72, p6_73,
    p6_74, p6_75, p6_76, p6_77, p6_78, p6_79, p6_80, p6_81, p6_82, p6_83,
    p6_84, p6_85, p6_86, p6_87]

end UI4.Small.Cert
