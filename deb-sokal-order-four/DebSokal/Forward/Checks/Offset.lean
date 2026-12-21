module

public import DebSokal.Forward.Tables.Offset

/-!
# The sign of the offset coefficient

Combine the 210 state checks for F10 into the transition hypothesis. Applying the
correction certificate gives nonnegativity of the coefficient of `y` after inserting any
list of positive factors.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma edge10_0000 : okStep bank10 0 0 0 0 = true := by decide +kernel
lemma edge10_0001 : okStep bank10 0 0 0 1 = true := by decide +kernel
lemma edge10_0002 : okStep bank10 0 0 0 2 = true := by decide +kernel
lemma edge10_0003 : okStep bank10 0 0 0 3 = true := by decide +kernel
lemma edge10_0004 : okStep bank10 0 0 0 4 = true := by decide +kernel
lemma edge10_0005 : okStep bank10 0 0 0 5 = true := by decide +kernel
lemma edge10_0006 : okStep bank10 0 0 0 6 = true := by decide +kernel
lemma edge10_0010 : okStep bank10 0 0 1 0 = true := by decide +kernel
lemma edge10_0011 : okStep bank10 0 0 1 1 = true := by decide +kernel
lemma edge10_0012 : okStep bank10 0 0 1 2 = true := by decide +kernel
lemma edge10_0013 : okStep bank10 0 0 1 3 = true := by decide +kernel
lemma edge10_0014 : okStep bank10 0 0 1 4 = true := by decide +kernel
lemma edge10_0015 : okStep bank10 0 0 1 5 = true := by decide +kernel
lemma edge10_0020 : okStep bank10 0 0 2 0 = true := by decide +kernel
lemma edge10_0021 : okStep bank10 0 0 2 1 = true := by decide +kernel
lemma edge10_0022 : okStep bank10 0 0 2 2 = true := by decide +kernel
lemma edge10_0023 : okStep bank10 0 0 2 3 = true := by decide +kernel
lemma edge10_0024 : okStep bank10 0 0 2 4 = true := by decide +kernel
lemma edge10_0030 : okStep bank10 0 0 3 0 = true := by decide +kernel
lemma edge10_0031 : okStep bank10 0 0 3 1 = true := by decide +kernel
lemma edge10_0032 : okStep bank10 0 0 3 2 = true := by decide +kernel
lemma edge10_0033 : okStep bank10 0 0 3 3 = true := by decide +kernel
lemma edge10_0040 : okStep bank10 0 0 4 0 = true := by decide +kernel
lemma edge10_0041 : okStep bank10 0 0 4 1 = true := by decide +kernel
lemma edge10_0042 : okStep bank10 0 0 4 2 = true := by decide +kernel
lemma edge10_0050 : okStep bank10 0 0 5 0 = true := by decide +kernel
lemma edge10_0051 : okStep bank10 0 0 5 1 = true := by decide +kernel
lemma edge10_0060 : okStep bank10 0 0 6 0 = true := by decide +kernel
lemma edge10_0100 : okStep bank10 0 1 0 0 = true := by decide +kernel
lemma edge10_0101 : okStep bank10 0 1 0 1 = true := by decide +kernel
lemma edge10_0102 : okStep bank10 0 1 0 2 = true := by decide +kernel
lemma edge10_0103 : okStep bank10 0 1 0 3 = true := by decide +kernel
lemma edge10_0104 : okStep bank10 0 1 0 4 = true := by decide +kernel
lemma edge10_0105 : okStep bank10 0 1 0 5 = true := by decide +kernel
lemma edge10_0110 : okStep bank10 0 1 1 0 = true := by decide +kernel
lemma edge10_0111 : okStep bank10 0 1 1 1 = true := by decide +kernel
lemma edge10_0112 : okStep bank10 0 1 1 2 = true := by decide +kernel
lemma edge10_0113 : okStep bank10 0 1 1 3 = true := by decide +kernel
lemma edge10_0114 : okStep bank10 0 1 1 4 = true := by decide +kernel
lemma edge10_0120 : okStep bank10 0 1 2 0 = true := by decide +kernel
lemma edge10_0121 : okStep bank10 0 1 2 1 = true := by decide +kernel
lemma edge10_0122 : okStep bank10 0 1 2 2 = true := by decide +kernel
lemma edge10_0123 : okStep bank10 0 1 2 3 = true := by decide +kernel
lemma edge10_0130 : okStep bank10 0 1 3 0 = true := by decide +kernel
lemma edge10_0131 : okStep bank10 0 1 3 1 = true := by decide +kernel
lemma edge10_0132 : okStep bank10 0 1 3 2 = true := by decide +kernel
lemma edge10_0140 : okStep bank10 0 1 4 0 = true := by decide +kernel
lemma edge10_0141 : okStep bank10 0 1 4 1 = true := by decide +kernel
lemma edge10_0150 : okStep bank10 0 1 5 0 = true := by decide +kernel
lemma edge10_0200 : okStep bank10 0 2 0 0 = true := by decide +kernel
lemma edge10_0201 : okStep bank10 0 2 0 1 = true := by decide +kernel
lemma edge10_0202 : okStep bank10 0 2 0 2 = true := by decide +kernel
lemma edge10_0203 : okStep bank10 0 2 0 3 = true := by decide +kernel
lemma edge10_0204 : okStep bank10 0 2 0 4 = true := by decide +kernel
lemma edge10_0210 : okStep bank10 0 2 1 0 = true := by decide +kernel
lemma edge10_0211 : okStep bank10 0 2 1 1 = true := by decide +kernel
lemma edge10_0212 : okStep bank10 0 2 1 2 = true := by decide +kernel
lemma edge10_0213 : okStep bank10 0 2 1 3 = true := by decide +kernel
lemma edge10_0220 : okStep bank10 0 2 2 0 = true := by decide +kernel
lemma edge10_0221 : okStep bank10 0 2 2 1 = true := by decide +kernel
lemma edge10_0222 : okStep bank10 0 2 2 2 = true := by decide +kernel
lemma edge10_0230 : okStep bank10 0 2 3 0 = true := by decide +kernel
lemma edge10_0231 : okStep bank10 0 2 3 1 = true := by decide +kernel
lemma edge10_0240 : okStep bank10 0 2 4 0 = true := by decide +kernel
lemma edge10_0300 : okStep bank10 0 3 0 0 = true := by decide +kernel
lemma edge10_0301 : okStep bank10 0 3 0 1 = true := by decide +kernel
lemma edge10_0302 : okStep bank10 0 3 0 2 = true := by decide +kernel
lemma edge10_0303 : okStep bank10 0 3 0 3 = true := by decide +kernel
lemma edge10_0310 : okStep bank10 0 3 1 0 = true := by decide +kernel
lemma edge10_0311 : okStep bank10 0 3 1 1 = true := by decide +kernel
lemma edge10_0312 : okStep bank10 0 3 1 2 = true := by decide +kernel
lemma edge10_0320 : okStep bank10 0 3 2 0 = true := by decide +kernel
lemma edge10_0321 : okStep bank10 0 3 2 1 = true := by decide +kernel
lemma edge10_0330 : okStep bank10 0 3 3 0 = true := by decide +kernel
lemma edge10_0400 : okStep bank10 0 4 0 0 = true := by decide +kernel
lemma edge10_0401 : okStep bank10 0 4 0 1 = true := by decide +kernel
lemma edge10_0402 : okStep bank10 0 4 0 2 = true := by decide +kernel
lemma edge10_0410 : okStep bank10 0 4 1 0 = true := by decide +kernel
lemma edge10_0411 : okStep bank10 0 4 1 1 = true := by decide +kernel
lemma edge10_0420 : okStep bank10 0 4 2 0 = true := by decide +kernel
lemma edge10_0500 : okStep bank10 0 5 0 0 = true := by decide +kernel
lemma edge10_0501 : okStep bank10 0 5 0 1 = true := by decide +kernel
lemma edge10_0510 : okStep bank10 0 5 1 0 = true := by decide +kernel
lemma edge10_0600 : okStep bank10 0 6 0 0 = true := by decide +kernel
lemma edge10_1000 : okStep bank10 1 0 0 0 = true := by decide +kernel
lemma edge10_1001 : okStep bank10 1 0 0 1 = true := by decide +kernel
lemma edge10_1002 : okStep bank10 1 0 0 2 = true := by decide +kernel
lemma edge10_1003 : okStep bank10 1 0 0 3 = true := by decide +kernel
lemma edge10_1004 : okStep bank10 1 0 0 4 = true := by decide +kernel
lemma edge10_1005 : okStep bank10 1 0 0 5 = true := by decide +kernel
lemma edge10_1010 : okStep bank10 1 0 1 0 = true := by decide +kernel
lemma edge10_1011 : okStep bank10 1 0 1 1 = true := by decide +kernel
lemma edge10_1012 : okStep bank10 1 0 1 2 = true := by decide +kernel
lemma edge10_1013 : okStep bank10 1 0 1 3 = true := by decide +kernel
lemma edge10_1014 : okStep bank10 1 0 1 4 = true := by decide +kernel
lemma edge10_1020 : okStep bank10 1 0 2 0 = true := by decide +kernel
lemma edge10_1021 : okStep bank10 1 0 2 1 = true := by decide +kernel
lemma edge10_1022 : okStep bank10 1 0 2 2 = true := by decide +kernel
lemma edge10_1023 : okStep bank10 1 0 2 3 = true := by decide +kernel
lemma edge10_1030 : okStep bank10 1 0 3 0 = true := by decide +kernel
lemma edge10_1031 : okStep bank10 1 0 3 1 = true := by decide +kernel
lemma edge10_1032 : okStep bank10 1 0 3 2 = true := by decide +kernel
lemma edge10_1040 : okStep bank10 1 0 4 0 = true := by decide +kernel
lemma edge10_1041 : okStep bank10 1 0 4 1 = true := by decide +kernel
lemma edge10_1050 : okStep bank10 1 0 5 0 = true := by decide +kernel
lemma edge10_1100 : okStep bank10 1 1 0 0 = true := by decide +kernel
lemma edge10_1101 : okStep bank10 1 1 0 1 = true := by decide +kernel
lemma edge10_1102 : okStep bank10 1 1 0 2 = true := by decide +kernel
lemma edge10_1103 : okStep bank10 1 1 0 3 = true := by decide +kernel
lemma edge10_1104 : okStep bank10 1 1 0 4 = true := by decide +kernel
lemma edge10_1110 : okStep bank10 1 1 1 0 = true := by decide +kernel
lemma edge10_1111 : okStep bank10 1 1 1 1 = true := by decide +kernel
lemma edge10_1112 : okStep bank10 1 1 1 2 = true := by decide +kernel
lemma edge10_1113 : okStep bank10 1 1 1 3 = true := by decide +kernel
lemma edge10_1120 : okStep bank10 1 1 2 0 = true := by decide +kernel
lemma edge10_1121 : okStep bank10 1 1 2 1 = true := by decide +kernel
lemma edge10_1122 : okStep bank10 1 1 2 2 = true := by decide +kernel
lemma edge10_1130 : okStep bank10 1 1 3 0 = true := by decide +kernel
lemma edge10_1131 : okStep bank10 1 1 3 1 = true := by decide +kernel
lemma edge10_1140 : okStep bank10 1 1 4 0 = true := by decide +kernel
lemma edge10_1200 : okStep bank10 1 2 0 0 = true := by decide +kernel
lemma edge10_1201 : okStep bank10 1 2 0 1 = true := by decide +kernel
lemma edge10_1202 : okStep bank10 1 2 0 2 = true := by decide +kernel
lemma edge10_1203 : okStep bank10 1 2 0 3 = true := by decide +kernel
lemma edge10_1210 : okStep bank10 1 2 1 0 = true := by decide +kernel
lemma edge10_1211 : okStep bank10 1 2 1 1 = true := by decide +kernel
lemma edge10_1212 : okStep bank10 1 2 1 2 = true := by decide +kernel
lemma edge10_1220 : okStep bank10 1 2 2 0 = true := by decide +kernel
lemma edge10_1221 : okStep bank10 1 2 2 1 = true := by decide +kernel
lemma edge10_1230 : okStep bank10 1 2 3 0 = true := by decide +kernel
lemma edge10_1300 : okStep bank10 1 3 0 0 = true := by decide +kernel
lemma edge10_1301 : okStep bank10 1 3 0 1 = true := by decide +kernel
lemma edge10_1302 : okStep bank10 1 3 0 2 = true := by decide +kernel
lemma edge10_1310 : okStep bank10 1 3 1 0 = true := by decide +kernel
lemma edge10_1311 : okStep bank10 1 3 1 1 = true := by decide +kernel
lemma edge10_1320 : okStep bank10 1 3 2 0 = true := by decide +kernel
lemma edge10_1400 : okStep bank10 1 4 0 0 = true := by decide +kernel
lemma edge10_1401 : okStep bank10 1 4 0 1 = true := by decide +kernel
lemma edge10_1410 : okStep bank10 1 4 1 0 = true := by decide +kernel
lemma edge10_1500 : okStep bank10 1 5 0 0 = true := by decide +kernel
lemma edge10_2000 : okStep bank10 2 0 0 0 = true := by decide +kernel
lemma edge10_2001 : okStep bank10 2 0 0 1 = true := by decide +kernel
lemma edge10_2002 : okStep bank10 2 0 0 2 = true := by decide +kernel
lemma edge10_2003 : okStep bank10 2 0 0 3 = true := by decide +kernel
lemma edge10_2004 : okStep bank10 2 0 0 4 = true := by decide +kernel
lemma edge10_2010 : okStep bank10 2 0 1 0 = true := by decide +kernel
lemma edge10_2011 : okStep bank10 2 0 1 1 = true := by decide +kernel
lemma edge10_2012 : okStep bank10 2 0 1 2 = true := by decide +kernel
lemma edge10_2013 : okStep bank10 2 0 1 3 = true := by decide +kernel
lemma edge10_2020 : okStep bank10 2 0 2 0 = true := by decide +kernel
lemma edge10_2021 : okStep bank10 2 0 2 1 = true := by decide +kernel
lemma edge10_2022 : okStep bank10 2 0 2 2 = true := by decide +kernel
lemma edge10_2030 : okStep bank10 2 0 3 0 = true := by decide +kernel
lemma edge10_2031 : okStep bank10 2 0 3 1 = true := by decide +kernel
lemma edge10_2040 : okStep bank10 2 0 4 0 = true := by decide +kernel
lemma edge10_2100 : okStep bank10 2 1 0 0 = true := by decide +kernel
lemma edge10_2101 : okStep bank10 2 1 0 1 = true := by decide +kernel
lemma edge10_2102 : okStep bank10 2 1 0 2 = true := by decide +kernel
lemma edge10_2103 : okStep bank10 2 1 0 3 = true := by decide +kernel
lemma edge10_2110 : okStep bank10 2 1 1 0 = true := by decide +kernel
lemma edge10_2111 : okStep bank10 2 1 1 1 = true := by decide +kernel
lemma edge10_2112 : okStep bank10 2 1 1 2 = true := by decide +kernel
lemma edge10_2120 : okStep bank10 2 1 2 0 = true := by decide +kernel
lemma edge10_2121 : okStep bank10 2 1 2 1 = true := by decide +kernel
lemma edge10_2130 : okStep bank10 2 1 3 0 = true := by decide +kernel
lemma edge10_2200 : okStep bank10 2 2 0 0 = true := by decide +kernel
lemma edge10_2201 : okStep bank10 2 2 0 1 = true := by decide +kernel
lemma edge10_2202 : okStep bank10 2 2 0 2 = true := by decide +kernel
lemma edge10_2210 : okStep bank10 2 2 1 0 = true := by decide +kernel
lemma edge10_2211 : okStep bank10 2 2 1 1 = true := by decide +kernel
lemma edge10_2220 : okStep bank10 2 2 2 0 = true := by decide +kernel
lemma edge10_2300 : okStep bank10 2 3 0 0 = true := by decide +kernel
lemma edge10_2301 : okStep bank10 2 3 0 1 = true := by decide +kernel
lemma edge10_2310 : okStep bank10 2 3 1 0 = true := by decide +kernel
lemma edge10_2400 : okStep bank10 2 4 0 0 = true := by decide +kernel
lemma edge10_3000 : okStep bank10 3 0 0 0 = true := by decide +kernel
lemma edge10_3001 : okStep bank10 3 0 0 1 = true := by decide +kernel
lemma edge10_3002 : okStep bank10 3 0 0 2 = true := by decide +kernel
lemma edge10_3003 : okStep bank10 3 0 0 3 = true := by decide +kernel
lemma edge10_3010 : okStep bank10 3 0 1 0 = true := by decide +kernel
lemma edge10_3011 : okStep bank10 3 0 1 1 = true := by decide +kernel
lemma edge10_3012 : okStep bank10 3 0 1 2 = true := by decide +kernel
lemma edge10_3020 : okStep bank10 3 0 2 0 = true := by decide +kernel
lemma edge10_3021 : okStep bank10 3 0 2 1 = true := by decide +kernel
lemma edge10_3030 : okStep bank10 3 0 3 0 = true := by decide +kernel
lemma edge10_3100 : okStep bank10 3 1 0 0 = true := by decide +kernel
lemma edge10_3101 : okStep bank10 3 1 0 1 = true := by decide +kernel
lemma edge10_3102 : okStep bank10 3 1 0 2 = true := by decide +kernel
lemma edge10_3110 : okStep bank10 3 1 1 0 = true := by decide +kernel
lemma edge10_3111 : okStep bank10 3 1 1 1 = true := by decide +kernel
lemma edge10_3120 : okStep bank10 3 1 2 0 = true := by decide +kernel
lemma edge10_3200 : okStep bank10 3 2 0 0 = true := by decide +kernel
lemma edge10_3201 : okStep bank10 3 2 0 1 = true := by decide +kernel
lemma edge10_3210 : okStep bank10 3 2 1 0 = true := by decide +kernel
lemma edge10_3300 : okStep bank10 3 3 0 0 = true := by decide +kernel
lemma edge10_4000 : okStep bank10 4 0 0 0 = true := by decide +kernel
lemma edge10_4001 : okStep bank10 4 0 0 1 = true := by decide +kernel
lemma edge10_4002 : okStep bank10 4 0 0 2 = true := by decide +kernel
lemma edge10_4010 : okStep bank10 4 0 1 0 = true := by decide +kernel
lemma edge10_4011 : okStep bank10 4 0 1 1 = true := by decide +kernel
lemma edge10_4020 : okStep bank10 4 0 2 0 = true := by decide +kernel
lemma edge10_4100 : okStep bank10 4 1 0 0 = true := by decide +kernel
lemma edge10_4101 : okStep bank10 4 1 0 1 = true := by decide +kernel
lemma edge10_4110 : okStep bank10 4 1 1 0 = true := by decide +kernel
lemma edge10_4200 : okStep bank10 4 2 0 0 = true := by decide +kernel
lemma edge10_5000 : okStep bank10 5 0 0 0 = true := by decide +kernel
lemma edge10_5001 : okStep bank10 5 0 0 1 = true := by decide +kernel
lemma edge10_5010 : okStep bank10 5 0 1 0 = true := by decide +kernel
lemma edge10_5100 : okStep bank10 5 1 0 0 = true := by decide +kernel
lemma edge10_6000 : okStep bank10 6 0 0 0 = true := by decide +kernel
lemma tick10 : simplex (okStep bank10) = true :=
  pack_edges (okStep bank10)
    edge10_0000 edge10_0001 edge10_0002 edge10_0003 edge10_0004 edge10_0005 edge10_0006
    edge10_0010 edge10_0011 edge10_0012 edge10_0013 edge10_0014 edge10_0015 edge10_0020
    edge10_0021 edge10_0022 edge10_0023 edge10_0024 edge10_0030 edge10_0031 edge10_0032
    edge10_0033 edge10_0040 edge10_0041 edge10_0042 edge10_0050 edge10_0051 edge10_0060
    edge10_0100 edge10_0101 edge10_0102 edge10_0103 edge10_0104 edge10_0105 edge10_0110
    edge10_0111 edge10_0112 edge10_0113 edge10_0114 edge10_0120 edge10_0121 edge10_0122
    edge10_0123 edge10_0130 edge10_0131 edge10_0132 edge10_0140 edge10_0141 edge10_0150
    edge10_0200 edge10_0201 edge10_0202 edge10_0203 edge10_0204 edge10_0210 edge10_0211
    edge10_0212 edge10_0213 edge10_0220 edge10_0221 edge10_0222 edge10_0230 edge10_0231
    edge10_0240 edge10_0300 edge10_0301 edge10_0302 edge10_0303 edge10_0310 edge10_0311
    edge10_0312 edge10_0320 edge10_0321 edge10_0330 edge10_0400 edge10_0401 edge10_0402
    edge10_0410 edge10_0411 edge10_0420 edge10_0500 edge10_0501 edge10_0510 edge10_0600
    edge10_1000 edge10_1001 edge10_1002 edge10_1003 edge10_1004 edge10_1005 edge10_1010
    edge10_1011 edge10_1012 edge10_1013 edge10_1014 edge10_1020 edge10_1021 edge10_1022
    edge10_1023 edge10_1030 edge10_1031 edge10_1032 edge10_1040 edge10_1041 edge10_1050
    edge10_1100 edge10_1101 edge10_1102 edge10_1103 edge10_1104 edge10_1110 edge10_1111
    edge10_1112 edge10_1113 edge10_1120 edge10_1121 edge10_1122 edge10_1130 edge10_1131
    edge10_1140 edge10_1200 edge10_1201 edge10_1202 edge10_1203 edge10_1210 edge10_1211
    edge10_1212 edge10_1220 edge10_1221 edge10_1230 edge10_1300 edge10_1301 edge10_1302
    edge10_1310 edge10_1311 edge10_1320 edge10_1400 edge10_1401 edge10_1410 edge10_1500
    edge10_2000 edge10_2001 edge10_2002 edge10_2003 edge10_2004 edge10_2010 edge10_2011
    edge10_2012 edge10_2013 edge10_2020 edge10_2021 edge10_2022 edge10_2030 edge10_2031
    edge10_2040 edge10_2100 edge10_2101 edge10_2102 edge10_2103 edge10_2110 edge10_2111
    edge10_2112 edge10_2120 edge10_2121 edge10_2130 edge10_2200 edge10_2201 edge10_2202
    edge10_2210 edge10_2211 edge10_2220 edge10_2300 edge10_2301 edge10_2310 edge10_2400
    edge10_3000 edge10_3001 edge10_3002 edge10_3003 edge10_3010 edge10_3011 edge10_3012
    edge10_3020 edge10_3021 edge10_3030 edge10_3100 edge10_3101 edge10_3102 edge10_3110
    edge10_3111 edge10_3120 edge10_3200 edge10_3201 edge10_3210 edge10_3300 edge10_4000
    edge10_4001 edge10_4002 edge10_4010 edge10_4011 edge10_4020 edge10_4100 edge10_4101
    edge10_4110 edge10_4200 edge10_5000 edge10_5001 edge10_5010 edge10_5100 edge10_6000
theorem good10 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F10) :=
  proves short10 tiny_pay10 tiny_extra10 pass10 tick10 l hl
end DebSokal.Four.Fwd
