module

public import KneserGrundy.Bounds

public section

namespace KneserGrundy.Finite

theorem balanced_11_33 {n : Nat} (hl : 33 ≤ n) (hm : n ≤ 33) :
    Balanced n 11 :=
  interval (u := 9) (hi := 352842) (bs :=
      [2, 4, 12, 33, 110, 430, 1463, 3976, 12694, 26023, 68668, 133236, 261855, 323220, 352842])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_11_34 {n : Nat} (hl : 34 ≤ n) (hm : n ≤ 38) :
    Balanced n 11 :=
  interval (u := 10) (hi := 352727) (bs :=
      [20, 143, 1375, 8472, 35061, 99974, 171990, 228184, 352727])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_11_39 {n : Nat} (hl : 39 ≤ n) (hm : n ≤ 45) :
    Balanced n 11 :=
  interval (u := 11) (hi := 352716) (bs :=
      [10510, 352716])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_11 {n : Nat} (hl : 33 ≤ n) (hm : n ≤ 45) :
    Balanced n 11 := by
  by_cases h33 : n ≤ 33
  · exact balanced_11_33 (by omega) h33
  by_cases h38 : n ≤ 38
  · exact balanced_11_34 (by omega) h38
  exact balanced_11_39 (by omega) hm

theorem balanced_12_36 {n : Nat} (hl : 36 ≤ n) (hm : n ≤ 37) :
    Balanced n 12 :=
  interval (u := 10) (hi := 1352228) (bs :=
      [2, 4, 12, 39, 132, 556, 2041, 6160, 23965, 73956, 168355, 395362, 657117, 1069575,
       1352228])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_12_38 {n : Nat} (hl : 38 ≤ n) (hm : n ≤ 48) :
    Balanced n 12 :=
  interval (u := 12) (hi := 1352078) (bs :=
      [132, 4514, 37746, 173345, 541156, 676039, 1035243, 1352078])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_12_49 {n : Nat} (hl : 49 ≤ n) (hm : n ≤ 49) :
    Balanced n 12 :=
  interval (u := 12) (hi := 1352078) (bs :=
      [1352078])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_12 {n : Nat} (hl : 36 ≤ n) (hm : n ≤ 49) :
    Balanced n 12 := by
  by_cases h37 : n ≤ 37
  · exact balanced_12_36 (by omega) h37
  by_cases h48 : n ≤ 48
  · exact balanced_12_38 (by omega) h48
  exact balanced_12_49 (by omega) hm

theorem balanced_13_39 {n : Nat} (hl : 39 ≤ n) (hm : n ≤ 40) :
    Balanced n 13 :=
  interval (u := 11) (hi := 5200475) (bs :=
      [2, 4, 12, 45, 156, 784, 4075, 16995, 60906, 230164, 705711, 1345812, 2958572, 4711615,
       5200475])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_13_41 {n : Nat} (hl : 41 ≤ n) (hm : n ≤ 49) :
    Balanced n 13 :=
  interval (u := 13) (hi := 5200300) (bs :=
      [156, 7580, 62985, 323322, 1301735, 3714842, 4828730, 5200300])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_13_50 {n : Nat} (hl : 50 ≤ n) (hm : n ≤ 53) :
    Balanced n 13 :=
  interval (u := 13) (hi := 5200300) (bs :=
      [1557829, 5200300])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_13 {n : Nat} (hl : 39 ≤ n) (hm : n ≤ 53) :
    Balanced n 13 := by
  by_cases h40 : n ≤ 40
  · exact balanced_13_39 (by omega) h40
  by_cases h49 : n ≤ 49
  · exact balanced_13_41 (by omega) h49
  exact balanced_13_50 (by omega) hm

theorem balanced_14_42 {n : Nat} (hl : 42 ≤ n) (hm : n ≤ 44) :
    Balanced n 14 :=
  interval (u := 12) (hi := 20058503) (bs :=
      [2, 4, 12, 51, 182, 980, 5398, 21681, 95194, 395054, 1331974, 2596899, 5966252, 9903840,
       18098915, 20058503])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_14_45 {n : Nat} (hl : 45 ≤ n) (hm : n ≤ 57) :
    Balanced n 14 :=
  interval (u := 14) (hi := 20058300) (bs :=
      [917, 38760, 911268, 5191719, 17421328, 20058300])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_14 {n : Nat} (hl : 42 ≤ n) (hm : n ≤ 57) :
    Balanced n 14 := by
  by_cases h44 : n ≤ 44
  · exact balanced_14_42 (by omega) h44
  exact balanced_14_45 (by omega) hm

theorem balanced_15_45 {n : Nat} (hl : 45 ≤ n) (hm : n ≤ 47) :
    Balanced n 15 :=
  interval (u := 13) (hi := 77558992) (bs :=
      [2, 4, 12, 57, 210, 1320, 8505, 53154, 208356, 911383, 3538404, 11240623, 20055135,
       44789745, 71805190, 77558992])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_15_48 {n : Nat} (hl : 48 ≤ n) (hm : n ≤ 61) :
    Balanced n 15 :=
  interval (u := 15) (hi := 77558760) (bs :=
      [1127, 101733, 2215323, 15897923, 38779380, 77558760])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_15 {n : Nat} (hl : 45 ≤ n) (hm : n ≤ 61) :
    Balanced n 15 := by
  by_cases h47 : n ≤ 47
  · exact balanced_15_45 (by omega) h47
  exact balanced_15_48 (by omega) hm

theorem balanced_16_48 {n : Nat} (hl : 48 ≤ n) (hm : n ≤ 52) :
    Balanced n 16 :=
  interval (u := 14) (hi := 300540459) (bs :=
      [2, 4, 12, 62, 240, 1608, 11049, 71492, 245156, 1273569, 4993873, 13721348, 34377741,
       79024403, 137300653, 150269805, 215337667, 300540459])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_16_53 {n : Nat} (hl : 53 ≤ n) (hm : n ≤ 65) :
    Balanced n 16 :=
  interval (u := 16) (hi := 300540195) (bs :=
      [23664, 8526316, 260829614, 300540195])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_16 {n : Nat} (hl : 48 ≤ n) (hm : n ≤ 65) :
    Balanced n 16 := by
  by_cases h52 : n ≤ 52
  · exact balanced_16_48 (by omega) h52
  exact balanced_16_53 (by omega) hm

theorem balanced_17_51 {n : Nat} (hl : 51 ≤ n) (hm : n ≤ 55) :
    Balanced n 17 :=
  interval (u := 15) (hi := 1166803407) (bs :=
      [2, 4, 12, 66, 272, 1928, 14178, 108233, 557658, 2612108, 12557287, 48993770, 152817500,
       295230881, 630699779, 1016167834, 1101941081, 1166803407])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_17_56 {n : Nat} (hl : 56 ≤ n) (hm : n ≤ 69) :
    Balanced n 17 :=
  interval (u := 17) (hi := 1166803110) (bs :=
      [31492, 16230304, 572910820, 1166803110])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_17 {n : Nat} (hl : 51 ≤ n) (hm : n ≤ 69) :
    Balanced n 17 := by
  by_cases h55 : n ≤ 55
  · exact balanced_17_51 (by omega) h55
  exact balanced_17_56 (by omega) hm

theorem balanced_18_54 {n : Nat} (hl : 54 ≤ n) (hm : n ≤ 59) :
    Balanced n 18 :=
  interval (u := 16) (hi := 4537567983) (bs :=
      [2, 4, 12, 70, 306, 2487, 19635, 151924, 1028698, 4217845, 22235378, 94508440, 312374513,
       582665948, 1326736175, 2182529810, 3436606783, 4537567983])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_18_60 {n : Nat} (hl : 60 ≤ n) (hm : n ≤ 73) :
    Balanced n 18 :=
  interval (u := 18) (hi := 4537567650) (bs :=
      [152218, 128139676, 4537567650])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_18 {n : Nat} (hl : 54 ≤ n) (hm : n ≤ 73) :
    Balanced n 18 := by
  by_cases h59 : n ≤ 59
  · exact balanced_18_54 (by omega) h59
  exact balanced_18_60 (by omega) hm

theorem balanced_19_57 {n : Nat} (hl : 57 ≤ n) (hm : n ≤ 62) :
    Balanced n 19 :=
  interval (u := 17) (hi := 17672632270) (bs :=
      [2, 4, 12, 74, 342, 2943, 31380, 333612, 2988767, 21154666, 110344898, 513308324,
       1101979746, 3302603465, 7106518119, 13647090499, 16778774363, 17672632270])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_19_63 {n : Nat} (hl : 63 ≤ n) (hm : n ≤ 77) :
    Balanced n 19 :=
  interval (u := 19) (hi := 17672631900) (bs :=
      [205551, 231261930, 15412047172, 17672631900])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_19 {n : Nat} (hl : 57 ≤ n) (hm : n ≤ 77) :
    Balanced n 19 := by
  by_cases h62 : n ≤ 62
  · exact balanced_19_57 (by omega) h62
  exact balanced_19_63 (by omega) hm

theorem balanced_20_60 {n : Nat} (hl : 60 ≤ n) (hm : n ≤ 66) :
    Balanced n 20 :=
  interval (u := 18) (hi := 68923264820) (bs :=
      [2, 4, 12, 77, 380, 3592, 40453, 470585, 5030636, 42582083, 272944535, 1327273107,
       4746012083, 8834753675, 20162425129, 33877291606, 59388734348, 68923264820])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_20_67 {n : Nat} (hl : 67 ≤ n) (hm : n ≤ 81) :
    Balanced n 20 :=
  interval (u := 20) (hi := 68923264410) (bs :=
      [982652, 2247980320, 68923264410])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_20 {n : Nat} (hl : 60 ≤ n) (hm : n ≤ 81) :
    Balanced n 20 := by
  by_cases h66 : n ≤ 66
  · exact balanced_20_60 (by omega) h66
  exact balanced_20_67 (by omega) hm

theorem balanced_21_63 {n : Nat} (hl : 63 ≤ n) (hm : n ≤ 69) :
    Balanced n 21 :=
  interval (u := 19) (hi := 269128937671) (bs :=
      [2, 4, 12, 79, 420, 4312, 49784, 632243, 7564903, 79743927, 599781989, 3275550329,
       13874842929, 38999199855, 68913249404, 154198455054, 250788308934, 269128937671])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_21_70 {n : Nat} (hl : 70 ≤ n) (hm : n ≤ 85) :
    Balanced n 21 :=
  interval (u := 21) (hi := 269128937220) (bs :=
      [1342165, 3998518260, 269128937220])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_21 {n : Nat} (hl : 63 ≤ n) (hm : n ≤ 85) :
    Balanced n 21 := by
  by_cases h69 : n ≤ 69
  · exact balanced_21_63 (by omega) h69
  exact balanced_21_70 (by omega) hm

theorem balanced_22_66 {n : Nat} (hl : 66 ≤ n) (hm : n ≤ 74) :
    Balanced n 22 :=
  interval (u := 20) (hi := 1052049482355) (bs :=
      [2, 4, 12, 81, 462, 4962, 60624, 827330, 10653461, 109705873, 897251985, 5268887220,
       22597552821, 72912234276, 134336456390, 302225122590, 502939406481, 526024740906,
       749051462189, 1052049482355])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_22_75 {n : Nat} (hl : 75 ≤ n) (hm : n ≤ 89) :
    Balanced n 22 :=
  interval (u := 22) (hi := 1052049481860) (bs :=
      [20622030, 152236255654, 1052049481860])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_22 {n : Nat} (hl : 66 ≤ n) (hm : n ≤ 89) :
    Balanced n 22 := by
  by_cases h74 : n ≤ 74
  · exact balanced_22_66 (by omega) h74
  exact balanced_22_75 (by omega) hm

theorem balanced_23_69 {n : Nat} (hl : 69 ≤ n) (hm : n ≤ 76) :
    Balanced n 23 :=
  interval (u := 21) (hi := 4116715364340) (bs :=
      [2, 4, 12, 83, 506, 6110, 96704, 1578433, 24143158, 264528524, 1893691095, 11052110218,
       55068412053, 224013790918, 789022992415, 2110180457912, 3794128601737, 4116715364340])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_23_77 {n : Nat} (hl : 77 ≤ n) (hm : n ≤ 93) :
    Balanced n 23 :=
  interval (u := 23) (hi := 4116715363800) (bs :=
      [8772660, 56655533439, 4116715363800])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_23 {n : Nat} (hl : 69 ≤ n) (hm : n ≤ 93) :
    Balanced n 23 := by
  by_cases h76 : n ≤ 76
  · exact balanced_23_69 (by omega) h76
  exact balanced_23_77 (by omega) hm

theorem balanced_24_72 {n : Nat} (hl : 72 ≤ n) (hm : n ≤ 81) :
    Balanced n 24 :=
  interval (u := 22) (hi := 16123801842138) (bs :=
      [2, 4, 12, 84, 552, 6957, 116354, 1969444, 33704067, 399162166, 3035275873, 18663095919,
       96522314105, 412639040116, 1337681522110, 2995216214010, 6370303498934, 8058338452314,
       12685348355667, 16123801842138])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_24_82 {n : Nat} (hl : 82 ≤ n) (hm : n ≤ 97) :
    Balanced n 24 :=
  interval (u := 24) (hi := 16123801841550) (bs :=
      [132968842, 2054561424812, 16123801841550])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_24 {n : Nat} (hl : 72 ≤ n) (hm : n ≤ 97) :
    Balanced n 24 := by
  by_cases h81 : n ≤ 81
  · exact balanced_24_72 (by omega) h81
  exact balanced_24_82 (by omega) hm

theorem balanced_25_75 {n : Nat} (hl : 75 ≤ n) (hm : n ≤ 84) :
    Balanced n 25 :=
  interval (u := 23) (hi := 63205303219513) (bs :=
      [2, 4, 12, 84, 600, 8334, 149784, 3197224, 57220163, 625004796, 4834729722, 31413012929,
       175808324469, 846827268792, 3429771857573, 10561709167990, 16123801841225,
       35688133265915, 58305255216303, 63205303219513])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_25_85 {n : Nat} (hl : 85 ≤ n) (hm : n ≤ 101) :
    Balanced n 25 :=
  interval (u := 25) (hi := 63205303218876) (bs :=
      [190381230, 3943709219313, 63205303218876])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_25 {n : Nat} (hl : 75 ≤ n) (hm : n ≤ 101) :
    Balanced n 25 := by
  by_cases h84 : n ≤ 84
  · exact balanced_25_75 (by omega) h84
  exact balanced_25_85 (by omega) hm

theorem balanced_26_78 {n : Nat} (hl : 78 ≤ n) (hm : n ≤ 88) :
    Balanced n 26 :=
  interval (u := 24) (hi := 247959266474741) (bs :=
      [2, 4, 12, 84, 646, 9498, 196833, 4664875, 86487687, 926222856, 7542252183, 51537984006,
       303704964601, 1551379722139, 6779133448260, 23924219261751, 66137512465056,
       119343746235078, 195246815328836, 247959266474741])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_26_89 {n : Nat} (hl : 89 ≤ n) (hm : n ≤ 105) :
    Balanced n 26 :=
  interval (u := 26) (hi := 247959266474052) (bs :=
      [860677428, 48304020962124, 247959266474052])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_26 {n : Nat} (hl : 78 ≤ n) (hm : n ≤ 105) :
    Balanced n 26 := by
  by_cases h88 : n ≤ 88
  · exact balanced_26_78 (by omega) h88
  exact balanced_26_89 (by omega) hm

theorem balanced_27_81 {n : Nat} (hl : 81 ≤ n) (hm : n ≤ 91) :
    Balanced n 27 :=
  interval (u := 25) (hi := 973469712824798) (bs :=
      [2, 4, 12, 84, 677, 10650, 242190, 6129882, 123825167, 1977018268, 31465676796,
       399598635707, 2735165057562, 13419674824753, 54761922078045, 185893129036043,
       472459736133123, 868031092809213, 973469712824798])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_27_92 {n : Nat} (hl : 92 ≤ n) (hm : n ≤ 109) :
    Balanced n 27 :=
  interval (u := 27) (hi := 973469712824056) (bs :=
      [1236914322, 94605656005713, 973469712824056])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_27 {n : Nat} (hl : 81 ≤ n) (hm : n ≤ 109) :
    Balanced n 27 := by
  by_cases h91 : n ≤ 91
  · exact balanced_27_81 (by omega) h91
  exact balanced_27_92 (by omega) hm

theorem balanced_28_84 {n : Nat} (hl : 84 ≤ n) (hm : n ≤ 96) :
    Balanced n 28 :=
  interval (u := 26) (hi := 3824345300381018) (bs :=
      [2, 4, 12, 84, 656, 10950, 227517, 6439867, 157991124, 1955398693, 26668743302,
       348870942744, 3253033730628, 20729892022576, 91402133945561, 267946328443705,
       486424657475622, 1098535143554079, 1823812867024749, 2033437002971550, 3008690601375668,
       3824345300381018])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_28_97 {n : Nat} (hl : 97 ≤ n) (hm : n ≤ 113) :
    Balanced n 28 :=
  interval (u := 28) (hi := 3824345300380220) (bs :=
      [16846512032, 2865426775860946, 3824345300380220])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_28 {n : Nat} (hl : 84 ≤ n) (hm : n ≤ 113) :
    Balanced n 28 := by
  by_cases h96 : n ≤ 96
  · exact balanced_28_84 (by omega) h96
  exact balanced_28_97 (by omega) hm

theorem balanced_29_87 {n : Nat} (hl : 87 ≤ n) (hm : n ≤ 98) :
    Balanced n 29 :=
  interval (u := 27) (hi := 15033633249771375) (bs :=
      [2, 4, 12, 84, 668, 12100, 329816, 10991021, 236013402, 6862601088, 149159237362,
       1409470780862, 14337371327049, 107316532639158, 503553920287901, 1983042688540516,
       3823916481402157, 8586825289175604, 14262473332793140, 15033633249771375])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_29_99 {n : Nat} (hl : 99 ≤ n) (hm : n ≤ 117) :
    Balanced n 29 :=
  interval (u := 29) (hi := 15033633249770520) (bs :=
      [8057961750, 938702814307337, 15033633249770520])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_29 {n : Nat} (hl : 87 ≤ n) (hm : n ≤ 117) :
    Balanced n 29 := by
  by_cases h98 : n ≤ 98
  · exact balanced_29_87 (by omega) h98
  exact balanced_29_99 (by omega) hm

theorem balanced_30_90 {n : Nat} (hl : 90 ≤ n) (hm : n ≤ 103) :
    Balanced n 30 :=
  interval (u := 28) (hi := 59132290782431627) (bs :=
      [2, 4, 12, 84, 586, 10516, 252096, 7565926, 254994838, 3949327460, 102958555644,
       1855846560640, 14136989726658, 78028911646631, 385381501855567, 1645394282361409,
       5687097431963097, 14394734373474821, 27401741570682744, 42145310541267574,
       59132290782431627])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_30_104 {n : Nat} (hl : 104 ≤ n) (hm : n ≤ 121) :
    Balanced n 30 :=
  interval (u := 30) (hi := 59132290782430712) (bs :=
      [109669785620, 29565712647178511, 59132290782430712])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_30 {n : Nat} (hl : 90 ≤ n) (hm : n ≤ 121) :
    Balanced n 30 := by
  by_cases h103 : n ≤ 103
  · exact balanced_30_90 (by omega) h103
  exact balanced_30_104 (by omega) hm

end KneserGrundy.Finite
