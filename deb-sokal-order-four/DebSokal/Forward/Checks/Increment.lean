module

public import DebSokal.Forward.Tables.Increment

/-!
# The sign of the increment coefficient

Check all four transitions separately at each of the 210 states in the simplex for F01.
Assemble the checks and apply the two square corrections to prove nonnegativity on ordered
columns for every positive root list.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma edge01_0000 : okStep bank01 0 0 0 0 = true := by decide +kernel
lemma edge01_0001 : okStep bank01 0 0 0 1 = true := by decide +kernel
lemma edge01_0002 : okStep bank01 0 0 0 2 = true := by decide +kernel
lemma edge01_0003 : okStep bank01 0 0 0 3 = true := by decide +kernel
lemma edge01_0004 : okStep bank01 0 0 0 4 = true := by decide +kernel
lemma edge01_0005 : okStep bank01 0 0 0 5 = true := by decide +kernel
lemma edge01_0006 : okStep bank01 0 0 0 6 = true := by decide +kernel
lemma edge01_0010 : okStep bank01 0 0 1 0 = true := by decide +kernel
lemma edge01_0011 : okStep bank01 0 0 1 1 = true := by decide +kernel
lemma edge01_0012 : okStep bank01 0 0 1 2 = true := by decide +kernel
lemma edge01_0013 : okStep bank01 0 0 1 3 = true := by decide +kernel
lemma edge01_0014 : okStep bank01 0 0 1 4 = true := by decide +kernel
lemma edge01_0015 : okStep bank01 0 0 1 5 = true := by decide +kernel
lemma edge01_0020 : okStep bank01 0 0 2 0 = true := by decide +kernel
lemma edge01_0021 : okStep bank01 0 0 2 1 = true := by decide +kernel
lemma edge01_0022 : okStep bank01 0 0 2 2 = true := by decide +kernel
lemma edge01_0023 : okStep bank01 0 0 2 3 = true := by decide +kernel
lemma edge01_0024 : okStep bank01 0 0 2 4 = true := by decide +kernel
lemma edge01_0030 : okStep bank01 0 0 3 0 = true := by decide +kernel
lemma edge01_0031 : okStep bank01 0 0 3 1 = true := by decide +kernel
lemma edge01_0032 : okStep bank01 0 0 3 2 = true := by decide +kernel
lemma edge01_0033 : okStep bank01 0 0 3 3 = true := by decide +kernel
lemma edge01_0040 : okStep bank01 0 0 4 0 = true := by decide +kernel
lemma edge01_0041 : okStep bank01 0 0 4 1 = true := by decide +kernel
lemma edge01_0042 : okStep bank01 0 0 4 2 = true := by decide +kernel
lemma edge01_0050 : okStep bank01 0 0 5 0 = true := by decide +kernel
lemma edge01_0051 : okStep bank01 0 0 5 1 = true := by decide +kernel
lemma edge01_0060 : okStep bank01 0 0 6 0 = true := by decide +kernel
lemma edge01_0100 : okStep bank01 0 1 0 0 = true := by decide +kernel
lemma edge01_0101 : okStep bank01 0 1 0 1 = true := by decide +kernel
lemma edge01_0102 : okStep bank01 0 1 0 2 = true := by decide +kernel
lemma edge01_0103 : okStep bank01 0 1 0 3 = true := by decide +kernel
lemma edge01_0104 : okStep bank01 0 1 0 4 = true := by decide +kernel
lemma edge01_0105 : okStep bank01 0 1 0 5 = true := by decide +kernel
lemma edge01_0110 : okStep bank01 0 1 1 0 = true := by decide +kernel
lemma edge01_0111 : okStep bank01 0 1 1 1 = true := by decide +kernel
lemma edge01_0112 : okStep bank01 0 1 1 2 = true := by decide +kernel
lemma edge01_0113 : okStep bank01 0 1 1 3 = true := by decide +kernel
lemma edge01_0114 : okStep bank01 0 1 1 4 = true := by decide +kernel
lemma edge01_0120 : okStep bank01 0 1 2 0 = true := by decide +kernel
lemma edge01_0121 : okStep bank01 0 1 2 1 = true := by decide +kernel
lemma edge01_0122 : okStep bank01 0 1 2 2 = true := by decide +kernel
lemma edge01_0123 : okStep bank01 0 1 2 3 = true := by decide +kernel
lemma edge01_0130 : okStep bank01 0 1 3 0 = true := by decide +kernel
lemma edge01_0131 : okStep bank01 0 1 3 1 = true := by decide +kernel
lemma edge01_0132 : okStep bank01 0 1 3 2 = true := by decide +kernel
lemma edge01_0140 : okStep bank01 0 1 4 0 = true := by decide +kernel
lemma edge01_0141 : okStep bank01 0 1 4 1 = true := by decide +kernel
lemma edge01_0150 : okStep bank01 0 1 5 0 = true := by decide +kernel
lemma edge01_0200 : okStep bank01 0 2 0 0 = true := by decide +kernel
lemma edge01_0201 : okStep bank01 0 2 0 1 = true := by decide +kernel
lemma edge01_0202 : okStep bank01 0 2 0 2 = true := by decide +kernel
lemma edge01_0203 : okStep bank01 0 2 0 3 = true := by decide +kernel
lemma edge01_0204 : okStep bank01 0 2 0 4 = true := by decide +kernel
lemma edge01_0210 : okStep bank01 0 2 1 0 = true := by decide +kernel
lemma edge01_0211 : okStep bank01 0 2 1 1 = true := by decide +kernel
lemma edge01_0212 : okStep bank01 0 2 1 2 = true := by decide +kernel
lemma edge01_0213 : okStep bank01 0 2 1 3 = true := by decide +kernel
lemma edge01_0220 : okStep bank01 0 2 2 0 = true := by decide +kernel
lemma edge01_0221 : okStep bank01 0 2 2 1 = true := by decide +kernel
lemma edge01_0222 : okStep bank01 0 2 2 2 = true := by decide +kernel
lemma edge01_0230 : okStep bank01 0 2 3 0 = true := by decide +kernel
lemma edge01_0231 : okStep bank01 0 2 3 1 = true := by decide +kernel
lemma edge01_0240 : okStep bank01 0 2 4 0 = true := by decide +kernel
lemma edge01_0300 : okStep bank01 0 3 0 0 = true := by decide +kernel
lemma edge01_0301 : okStep bank01 0 3 0 1 = true := by decide +kernel
lemma edge01_0302 : okStep bank01 0 3 0 2 = true := by decide +kernel
lemma edge01_0303 : okStep bank01 0 3 0 3 = true := by decide +kernel
lemma edge01_0310 : okStep bank01 0 3 1 0 = true := by decide +kernel
lemma edge01_0311 : okStep bank01 0 3 1 1 = true := by decide +kernel
lemma edge01_0312 : okStep bank01 0 3 1 2 = true := by decide +kernel
lemma edge01_0320 : okStep bank01 0 3 2 0 = true := by decide +kernel
lemma edge01_0321 : okStep bank01 0 3 2 1 = true := by decide +kernel
lemma edge01_0330 : okStep bank01 0 3 3 0 = true := by decide +kernel
lemma edge01_0400 : okStep bank01 0 4 0 0 = true := by decide +kernel
lemma edge01_0401 : okStep bank01 0 4 0 1 = true := by decide +kernel
lemma edge01_0402 : okStep bank01 0 4 0 2 = true := by decide +kernel
lemma edge01_0410 : okStep bank01 0 4 1 0 = true := by decide +kernel
lemma edge01_0411 : okStep bank01 0 4 1 1 = true := by decide +kernel
lemma edge01_0420 : okStep bank01 0 4 2 0 = true := by decide +kernel
lemma edge01_0500 : okStep bank01 0 5 0 0 = true := by decide +kernel
lemma edge01_0501 : okStep bank01 0 5 0 1 = true := by decide +kernel
lemma edge01_0510 : okStep bank01 0 5 1 0 = true := by decide +kernel
lemma edge01_0600 : okStep bank01 0 6 0 0 = true := by decide +kernel
lemma edge01_1000 : okStep bank01 1 0 0 0 = true := by decide +kernel
lemma edge01_1001 : okStep bank01 1 0 0 1 = true := by decide +kernel
lemma edge01_1002 : okStep bank01 1 0 0 2 = true := by decide +kernel
lemma edge01_1003 : okStep bank01 1 0 0 3 = true := by decide +kernel
lemma edge01_1004 : okStep bank01 1 0 0 4 = true := by decide +kernel
lemma edge01_1005 : okStep bank01 1 0 0 5 = true := by decide +kernel
lemma edge01_1010 : okStep bank01 1 0 1 0 = true := by decide +kernel
lemma edge01_1011 : okStep bank01 1 0 1 1 = true := by decide +kernel
lemma edge01_1012 : okStep bank01 1 0 1 2 = true := by decide +kernel
lemma edge01_1013 : okStep bank01 1 0 1 3 = true := by decide +kernel
lemma edge01_1014 : okStep bank01 1 0 1 4 = true := by decide +kernel
lemma edge01_1020 : okStep bank01 1 0 2 0 = true := by decide +kernel
lemma edge01_1021 : okStep bank01 1 0 2 1 = true := by decide +kernel
lemma edge01_1022 : okStep bank01 1 0 2 2 = true := by decide +kernel
lemma edge01_1023 : okStep bank01 1 0 2 3 = true := by decide +kernel
lemma edge01_1030 : okStep bank01 1 0 3 0 = true := by decide +kernel
lemma edge01_1031 : okStep bank01 1 0 3 1 = true := by decide +kernel
lemma edge01_1032 : okStep bank01 1 0 3 2 = true := by decide +kernel
lemma edge01_1040 : okStep bank01 1 0 4 0 = true := by decide +kernel
lemma edge01_1041 : okStep bank01 1 0 4 1 = true := by decide +kernel
lemma edge01_1050 : okStep bank01 1 0 5 0 = true := by decide +kernel
lemma edge01_1100 : okStep bank01 1 1 0 0 = true := by decide +kernel
lemma edge01_1101 : okStep bank01 1 1 0 1 = true := by decide +kernel
lemma edge01_1102 : okStep bank01 1 1 0 2 = true := by decide +kernel
lemma edge01_1103 : okStep bank01 1 1 0 3 = true := by decide +kernel
lemma edge01_1104 : okStep bank01 1 1 0 4 = true := by decide +kernel
lemma edge01_1110 : okStep bank01 1 1 1 0 = true := by decide +kernel
lemma edge01_1111 : okStep bank01 1 1 1 1 = true := by decide +kernel
lemma edge01_1112 : okStep bank01 1 1 1 2 = true := by decide +kernel
lemma edge01_1113 : okStep bank01 1 1 1 3 = true := by decide +kernel
lemma edge01_1120 : okStep bank01 1 1 2 0 = true := by decide +kernel
lemma edge01_1121 : okStep bank01 1 1 2 1 = true := by decide +kernel
lemma edge01_1122 : okStep bank01 1 1 2 2 = true := by decide +kernel
lemma edge01_1130 : okStep bank01 1 1 3 0 = true := by decide +kernel
lemma edge01_1131 : okStep bank01 1 1 3 1 = true := by decide +kernel
lemma edge01_1140 : okStep bank01 1 1 4 0 = true := by decide +kernel
lemma edge01_1200 : okStep bank01 1 2 0 0 = true := by decide +kernel
lemma edge01_1201 : okStep bank01 1 2 0 1 = true := by decide +kernel
lemma edge01_1202 : okStep bank01 1 2 0 2 = true := by decide +kernel
lemma edge01_1203 : okStep bank01 1 2 0 3 = true := by decide +kernel
lemma edge01_1210 : okStep bank01 1 2 1 0 = true := by decide +kernel
lemma edge01_1211 : okStep bank01 1 2 1 1 = true := by decide +kernel
lemma edge01_1212 : okStep bank01 1 2 1 2 = true := by decide +kernel
lemma edge01_1220 : okStep bank01 1 2 2 0 = true := by decide +kernel
lemma edge01_1221 : okStep bank01 1 2 2 1 = true := by decide +kernel
lemma edge01_1230 : okStep bank01 1 2 3 0 = true := by decide +kernel
lemma edge01_1300 : okStep bank01 1 3 0 0 = true := by decide +kernel
lemma edge01_1301 : okStep bank01 1 3 0 1 = true := by decide +kernel
lemma edge01_1302 : okStep bank01 1 3 0 2 = true := by decide +kernel
lemma edge01_1310 : okStep bank01 1 3 1 0 = true := by decide +kernel
lemma edge01_1311 : okStep bank01 1 3 1 1 = true := by decide +kernel
lemma edge01_1320 : okStep bank01 1 3 2 0 = true := by decide +kernel
lemma edge01_1400 : okStep bank01 1 4 0 0 = true := by decide +kernel
lemma edge01_1401 : okStep bank01 1 4 0 1 = true := by decide +kernel
lemma edge01_1410 : okStep bank01 1 4 1 0 = true := by decide +kernel
lemma edge01_1500 : okStep bank01 1 5 0 0 = true := by decide +kernel
lemma edge01_2000 : okStep bank01 2 0 0 0 = true := by decide +kernel
lemma edge01_2001 : okStep bank01 2 0 0 1 = true := by decide +kernel
lemma edge01_2002 : okStep bank01 2 0 0 2 = true := by decide +kernel
lemma edge01_2003 : okStep bank01 2 0 0 3 = true := by decide +kernel
lemma edge01_2004 : okStep bank01 2 0 0 4 = true := by decide +kernel
lemma edge01_2010 : okStep bank01 2 0 1 0 = true := by decide +kernel
lemma edge01_2011 : okStep bank01 2 0 1 1 = true := by decide +kernel
lemma edge01_2012 : okStep bank01 2 0 1 2 = true := by decide +kernel
lemma edge01_2013 : okStep bank01 2 0 1 3 = true := by decide +kernel
lemma edge01_2020 : okStep bank01 2 0 2 0 = true := by decide +kernel
lemma edge01_2021 : okStep bank01 2 0 2 1 = true := by decide +kernel
lemma edge01_2022 : okStep bank01 2 0 2 2 = true := by decide +kernel
lemma edge01_2030 : okStep bank01 2 0 3 0 = true := by decide +kernel
lemma edge01_2031 : okStep bank01 2 0 3 1 = true := by decide +kernel
lemma edge01_2040 : okStep bank01 2 0 4 0 = true := by decide +kernel
lemma edge01_2100 : okStep bank01 2 1 0 0 = true := by decide +kernel
lemma edge01_2101 : okStep bank01 2 1 0 1 = true := by decide +kernel
lemma edge01_2102 : okStep bank01 2 1 0 2 = true := by decide +kernel
lemma edge01_2103 : okStep bank01 2 1 0 3 = true := by decide +kernel
lemma edge01_2110 : okStep bank01 2 1 1 0 = true := by decide +kernel
lemma edge01_2111 : okStep bank01 2 1 1 1 = true := by decide +kernel
lemma edge01_2112 : okStep bank01 2 1 1 2 = true := by decide +kernel
lemma edge01_2120 : okStep bank01 2 1 2 0 = true := by decide +kernel
lemma edge01_2121 : okStep bank01 2 1 2 1 = true := by decide +kernel
lemma edge01_2130 : okStep bank01 2 1 3 0 = true := by decide +kernel
lemma edge01_2200 : okStep bank01 2 2 0 0 = true := by decide +kernel
lemma edge01_2201 : okStep bank01 2 2 0 1 = true := by decide +kernel
lemma edge01_2202 : okStep bank01 2 2 0 2 = true := by decide +kernel
lemma edge01_2210 : okStep bank01 2 2 1 0 = true := by decide +kernel
lemma edge01_2211 : okStep bank01 2 2 1 1 = true := by decide +kernel
lemma edge01_2220 : okStep bank01 2 2 2 0 = true := by decide +kernel
lemma edge01_2300 : okStep bank01 2 3 0 0 = true := by decide +kernel
lemma edge01_2301 : okStep bank01 2 3 0 1 = true := by decide +kernel
lemma edge01_2310 : okStep bank01 2 3 1 0 = true := by decide +kernel
lemma edge01_2400 : okStep bank01 2 4 0 0 = true := by decide +kernel
lemma edge01_3000 : okStep bank01 3 0 0 0 = true := by decide +kernel
lemma edge01_3001 : okStep bank01 3 0 0 1 = true := by decide +kernel
lemma edge01_3002 : okStep bank01 3 0 0 2 = true := by decide +kernel
lemma edge01_3003 : okStep bank01 3 0 0 3 = true := by decide +kernel
lemma edge01_3010 : okStep bank01 3 0 1 0 = true := by decide +kernel
lemma edge01_3011 : okStep bank01 3 0 1 1 = true := by decide +kernel
lemma edge01_3012 : okStep bank01 3 0 1 2 = true := by decide +kernel
lemma edge01_3020 : okStep bank01 3 0 2 0 = true := by decide +kernel
lemma edge01_3021 : okStep bank01 3 0 2 1 = true := by decide +kernel
lemma edge01_3030 : okStep bank01 3 0 3 0 = true := by decide +kernel
lemma edge01_3100 : okStep bank01 3 1 0 0 = true := by decide +kernel
lemma edge01_3101 : okStep bank01 3 1 0 1 = true := by decide +kernel
lemma edge01_3102 : okStep bank01 3 1 0 2 = true := by decide +kernel
lemma edge01_3110 : okStep bank01 3 1 1 0 = true := by decide +kernel
lemma edge01_3111 : okStep bank01 3 1 1 1 = true := by decide +kernel
lemma edge01_3120 : okStep bank01 3 1 2 0 = true := by decide +kernel
lemma edge01_3200 : okStep bank01 3 2 0 0 = true := by decide +kernel
lemma edge01_3201 : okStep bank01 3 2 0 1 = true := by decide +kernel
lemma edge01_3210 : okStep bank01 3 2 1 0 = true := by decide +kernel
lemma edge01_3300 : okStep bank01 3 3 0 0 = true := by decide +kernel
lemma edge01_4000 : okStep bank01 4 0 0 0 = true := by decide +kernel
lemma edge01_4001 : okStep bank01 4 0 0 1 = true := by decide +kernel
lemma edge01_4002 : okStep bank01 4 0 0 2 = true := by decide +kernel
lemma edge01_4010 : okStep bank01 4 0 1 0 = true := by decide +kernel
lemma edge01_4011 : okStep bank01 4 0 1 1 = true := by decide +kernel
lemma edge01_4020 : okStep bank01 4 0 2 0 = true := by decide +kernel
lemma edge01_4100 : okStep bank01 4 1 0 0 = true := by decide +kernel
lemma edge01_4101 : okStep bank01 4 1 0 1 = true := by decide +kernel
lemma edge01_4110 : okStep bank01 4 1 1 0 = true := by decide +kernel
lemma edge01_4200 : okStep bank01 4 2 0 0 = true := by decide +kernel
lemma edge01_5000 : okStep bank01 5 0 0 0 = true := by decide +kernel
lemma edge01_5001 : okStep bank01 5 0 0 1 = true := by decide +kernel
lemma edge01_5010 : okStep bank01 5 0 1 0 = true := by decide +kernel
lemma edge01_5100 : okStep bank01 5 1 0 0 = true := by decide +kernel
lemma edge01_6000 : okStep bank01 6 0 0 0 = true := by decide +kernel
lemma tick01 : simplex (okStep bank01) = true :=
  pack_edges (okStep bank01)
    edge01_0000 edge01_0001 edge01_0002 edge01_0003 edge01_0004 edge01_0005 edge01_0006
    edge01_0010 edge01_0011 edge01_0012 edge01_0013 edge01_0014 edge01_0015 edge01_0020
    edge01_0021 edge01_0022 edge01_0023 edge01_0024 edge01_0030 edge01_0031 edge01_0032
    edge01_0033 edge01_0040 edge01_0041 edge01_0042 edge01_0050 edge01_0051 edge01_0060
    edge01_0100 edge01_0101 edge01_0102 edge01_0103 edge01_0104 edge01_0105 edge01_0110
    edge01_0111 edge01_0112 edge01_0113 edge01_0114 edge01_0120 edge01_0121 edge01_0122
    edge01_0123 edge01_0130 edge01_0131 edge01_0132 edge01_0140 edge01_0141 edge01_0150
    edge01_0200 edge01_0201 edge01_0202 edge01_0203 edge01_0204 edge01_0210 edge01_0211
    edge01_0212 edge01_0213 edge01_0220 edge01_0221 edge01_0222 edge01_0230 edge01_0231
    edge01_0240 edge01_0300 edge01_0301 edge01_0302 edge01_0303 edge01_0310 edge01_0311
    edge01_0312 edge01_0320 edge01_0321 edge01_0330 edge01_0400 edge01_0401 edge01_0402
    edge01_0410 edge01_0411 edge01_0420 edge01_0500 edge01_0501 edge01_0510 edge01_0600
    edge01_1000 edge01_1001 edge01_1002 edge01_1003 edge01_1004 edge01_1005 edge01_1010
    edge01_1011 edge01_1012 edge01_1013 edge01_1014 edge01_1020 edge01_1021 edge01_1022
    edge01_1023 edge01_1030 edge01_1031 edge01_1032 edge01_1040 edge01_1041 edge01_1050
    edge01_1100 edge01_1101 edge01_1102 edge01_1103 edge01_1104 edge01_1110 edge01_1111
    edge01_1112 edge01_1113 edge01_1120 edge01_1121 edge01_1122 edge01_1130 edge01_1131
    edge01_1140 edge01_1200 edge01_1201 edge01_1202 edge01_1203 edge01_1210 edge01_1211
    edge01_1212 edge01_1220 edge01_1221 edge01_1230 edge01_1300 edge01_1301 edge01_1302
    edge01_1310 edge01_1311 edge01_1320 edge01_1400 edge01_1401 edge01_1410 edge01_1500
    edge01_2000 edge01_2001 edge01_2002 edge01_2003 edge01_2004 edge01_2010 edge01_2011
    edge01_2012 edge01_2013 edge01_2020 edge01_2021 edge01_2022 edge01_2030 edge01_2031
    edge01_2040 edge01_2100 edge01_2101 edge01_2102 edge01_2103 edge01_2110 edge01_2111
    edge01_2112 edge01_2120 edge01_2121 edge01_2130 edge01_2200 edge01_2201 edge01_2202
    edge01_2210 edge01_2211 edge01_2220 edge01_2300 edge01_2301 edge01_2310 edge01_2400
    edge01_3000 edge01_3001 edge01_3002 edge01_3003 edge01_3010 edge01_3011 edge01_3012
    edge01_3020 edge01_3021 edge01_3030 edge01_3100 edge01_3101 edge01_3102 edge01_3110
    edge01_3111 edge01_3120 edge01_3200 edge01_3201 edge01_3210 edge01_3300 edge01_4000
    edge01_4001 edge01_4002 edge01_4010 edge01_4011 edge01_4020 edge01_4100 edge01_4101
    edge01_4110 edge01_4200 edge01_5000 edge01_5001 edge01_5010 edge01_5100 edge01_6000
theorem good01 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F01) :=
  proves short01 tiny_pay01 tiny_extra01 pass01 tick01 l hl
end DebSokal.Four.Fwd
