module

public import DebSokal.Forward.Tables.MixedAndIncrementSquare

/-!
# Signs of the mixed term and squared increment

For each of F11 and F02, combine the individual state checks into a simplex check of the
four actions. The corresponding correction certificates give both sign inequalities for
arbitrary positive root lists.
-/

@[expose] public section

namespace DebSokal.Four.Fwd
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

lemma edge11_0000 : okStep bank11 0 0 0 0 = true := by decide +kernel
lemma edge11_0001 : okStep bank11 0 0 0 1 = true := by decide +kernel
lemma edge11_0002 : okStep bank11 0 0 0 2 = true := by decide +kernel
lemma edge11_0003 : okStep bank11 0 0 0 3 = true := by decide +kernel
lemma edge11_0004 : okStep bank11 0 0 0 4 = true := by decide +kernel
lemma edge11_0005 : okStep bank11 0 0 0 5 = true := by decide +kernel
lemma edge11_0006 : okStep bank11 0 0 0 6 = true := by decide +kernel
lemma edge11_0010 : okStep bank11 0 0 1 0 = true := by decide +kernel
lemma edge11_0011 : okStep bank11 0 0 1 1 = true := by decide +kernel
lemma edge11_0012 : okStep bank11 0 0 1 2 = true := by decide +kernel
lemma edge11_0013 : okStep bank11 0 0 1 3 = true := by decide +kernel
lemma edge11_0014 : okStep bank11 0 0 1 4 = true := by decide +kernel
lemma edge11_0015 : okStep bank11 0 0 1 5 = true := by decide +kernel
lemma edge11_0020 : okStep bank11 0 0 2 0 = true := by decide +kernel
lemma edge11_0021 : okStep bank11 0 0 2 1 = true := by decide +kernel
lemma edge11_0022 : okStep bank11 0 0 2 2 = true := by decide +kernel
lemma edge11_0023 : okStep bank11 0 0 2 3 = true := by decide +kernel
lemma edge11_0024 : okStep bank11 0 0 2 4 = true := by decide +kernel
lemma edge11_0030 : okStep bank11 0 0 3 0 = true := by decide +kernel
lemma edge11_0031 : okStep bank11 0 0 3 1 = true := by decide +kernel
lemma edge11_0032 : okStep bank11 0 0 3 2 = true := by decide +kernel
lemma edge11_0033 : okStep bank11 0 0 3 3 = true := by decide +kernel
lemma edge11_0040 : okStep bank11 0 0 4 0 = true := by decide +kernel
lemma edge11_0041 : okStep bank11 0 0 4 1 = true := by decide +kernel
lemma edge11_0042 : okStep bank11 0 0 4 2 = true := by decide +kernel
lemma edge11_0050 : okStep bank11 0 0 5 0 = true := by decide +kernel
lemma edge11_0051 : okStep bank11 0 0 5 1 = true := by decide +kernel
lemma edge11_0060 : okStep bank11 0 0 6 0 = true := by decide +kernel
lemma edge11_0100 : okStep bank11 0 1 0 0 = true := by decide +kernel
lemma edge11_0101 : okStep bank11 0 1 0 1 = true := by decide +kernel
lemma edge11_0102 : okStep bank11 0 1 0 2 = true := by decide +kernel
lemma edge11_0103 : okStep bank11 0 1 0 3 = true := by decide +kernel
lemma edge11_0104 : okStep bank11 0 1 0 4 = true := by decide +kernel
lemma edge11_0105 : okStep bank11 0 1 0 5 = true := by decide +kernel
lemma edge11_0110 : okStep bank11 0 1 1 0 = true := by decide +kernel
lemma edge11_0111 : okStep bank11 0 1 1 1 = true := by decide +kernel
lemma edge11_0112 : okStep bank11 0 1 1 2 = true := by decide +kernel
lemma edge11_0113 : okStep bank11 0 1 1 3 = true := by decide +kernel
lemma edge11_0114 : okStep bank11 0 1 1 4 = true := by decide +kernel
lemma edge11_0120 : okStep bank11 0 1 2 0 = true := by decide +kernel
lemma edge11_0121 : okStep bank11 0 1 2 1 = true := by decide +kernel
lemma edge11_0122 : okStep bank11 0 1 2 2 = true := by decide +kernel
lemma edge11_0123 : okStep bank11 0 1 2 3 = true := by decide +kernel
lemma edge11_0130 : okStep bank11 0 1 3 0 = true := by decide +kernel
lemma edge11_0131 : okStep bank11 0 1 3 1 = true := by decide +kernel
lemma edge11_0132 : okStep bank11 0 1 3 2 = true := by decide +kernel
lemma edge11_0140 : okStep bank11 0 1 4 0 = true := by decide +kernel
lemma edge11_0141 : okStep bank11 0 1 4 1 = true := by decide +kernel
lemma edge11_0150 : okStep bank11 0 1 5 0 = true := by decide +kernel
lemma edge11_0200 : okStep bank11 0 2 0 0 = true := by decide +kernel
lemma edge11_0201 : okStep bank11 0 2 0 1 = true := by decide +kernel
lemma edge11_0202 : okStep bank11 0 2 0 2 = true := by decide +kernel
lemma edge11_0203 : okStep bank11 0 2 0 3 = true := by decide +kernel
lemma edge11_0204 : okStep bank11 0 2 0 4 = true := by decide +kernel
lemma edge11_0210 : okStep bank11 0 2 1 0 = true := by decide +kernel
lemma edge11_0211 : okStep bank11 0 2 1 1 = true := by decide +kernel
lemma edge11_0212 : okStep bank11 0 2 1 2 = true := by decide +kernel
lemma edge11_0213 : okStep bank11 0 2 1 3 = true := by decide +kernel
lemma edge11_0220 : okStep bank11 0 2 2 0 = true := by decide +kernel
lemma edge11_0221 : okStep bank11 0 2 2 1 = true := by decide +kernel
lemma edge11_0222 : okStep bank11 0 2 2 2 = true := by decide +kernel
lemma edge11_0230 : okStep bank11 0 2 3 0 = true := by decide +kernel
lemma edge11_0231 : okStep bank11 0 2 3 1 = true := by decide +kernel
lemma edge11_0240 : okStep bank11 0 2 4 0 = true := by decide +kernel
lemma edge11_0300 : okStep bank11 0 3 0 0 = true := by decide +kernel
lemma edge11_0301 : okStep bank11 0 3 0 1 = true := by decide +kernel
lemma edge11_0302 : okStep bank11 0 3 0 2 = true := by decide +kernel
lemma edge11_0303 : okStep bank11 0 3 0 3 = true := by decide +kernel
lemma edge11_0310 : okStep bank11 0 3 1 0 = true := by decide +kernel
lemma edge11_0311 : okStep bank11 0 3 1 1 = true := by decide +kernel
lemma edge11_0312 : okStep bank11 0 3 1 2 = true := by decide +kernel
lemma edge11_0320 : okStep bank11 0 3 2 0 = true := by decide +kernel
lemma edge11_0321 : okStep bank11 0 3 2 1 = true := by decide +kernel
lemma edge11_0330 : okStep bank11 0 3 3 0 = true := by decide +kernel
lemma edge11_0400 : okStep bank11 0 4 0 0 = true := by decide +kernel
lemma edge11_0401 : okStep bank11 0 4 0 1 = true := by decide +kernel
lemma edge11_0402 : okStep bank11 0 4 0 2 = true := by decide +kernel
lemma edge11_0410 : okStep bank11 0 4 1 0 = true := by decide +kernel
lemma edge11_0411 : okStep bank11 0 4 1 1 = true := by decide +kernel
lemma edge11_0420 : okStep bank11 0 4 2 0 = true := by decide +kernel
lemma edge11_0500 : okStep bank11 0 5 0 0 = true := by decide +kernel
lemma edge11_0501 : okStep bank11 0 5 0 1 = true := by decide +kernel
lemma edge11_0510 : okStep bank11 0 5 1 0 = true := by decide +kernel
lemma edge11_0600 : okStep bank11 0 6 0 0 = true := by decide +kernel
lemma edge11_1000 : okStep bank11 1 0 0 0 = true := by decide +kernel
lemma edge11_1001 : okStep bank11 1 0 0 1 = true := by decide +kernel
lemma edge11_1002 : okStep bank11 1 0 0 2 = true := by decide +kernel
lemma edge11_1003 : okStep bank11 1 0 0 3 = true := by decide +kernel
lemma edge11_1004 : okStep bank11 1 0 0 4 = true := by decide +kernel
lemma edge11_1005 : okStep bank11 1 0 0 5 = true := by decide +kernel
lemma edge11_1010 : okStep bank11 1 0 1 0 = true := by decide +kernel
lemma edge11_1011 : okStep bank11 1 0 1 1 = true := by decide +kernel
lemma edge11_1012 : okStep bank11 1 0 1 2 = true := by decide +kernel
lemma edge11_1013 : okStep bank11 1 0 1 3 = true := by decide +kernel
lemma edge11_1014 : okStep bank11 1 0 1 4 = true := by decide +kernel
lemma edge11_1020 : okStep bank11 1 0 2 0 = true := by decide +kernel
lemma edge11_1021 : okStep bank11 1 0 2 1 = true := by decide +kernel
lemma edge11_1022 : okStep bank11 1 0 2 2 = true := by decide +kernel
lemma edge11_1023 : okStep bank11 1 0 2 3 = true := by decide +kernel
lemma edge11_1030 : okStep bank11 1 0 3 0 = true := by decide +kernel
lemma edge11_1031 : okStep bank11 1 0 3 1 = true := by decide +kernel
lemma edge11_1032 : okStep bank11 1 0 3 2 = true := by decide +kernel
lemma edge11_1040 : okStep bank11 1 0 4 0 = true := by decide +kernel
lemma edge11_1041 : okStep bank11 1 0 4 1 = true := by decide +kernel
lemma edge11_1050 : okStep bank11 1 0 5 0 = true := by decide +kernel
lemma edge11_1100 : okStep bank11 1 1 0 0 = true := by decide +kernel
lemma edge11_1101 : okStep bank11 1 1 0 1 = true := by decide +kernel
lemma edge11_1102 : okStep bank11 1 1 0 2 = true := by decide +kernel
lemma edge11_1103 : okStep bank11 1 1 0 3 = true := by decide +kernel
lemma edge11_1104 : okStep bank11 1 1 0 4 = true := by decide +kernel
lemma edge11_1110 : okStep bank11 1 1 1 0 = true := by decide +kernel
lemma edge11_1111 : okStep bank11 1 1 1 1 = true := by decide +kernel
lemma edge11_1112 : okStep bank11 1 1 1 2 = true := by decide +kernel
lemma edge11_1113 : okStep bank11 1 1 1 3 = true := by decide +kernel
lemma edge11_1120 : okStep bank11 1 1 2 0 = true := by decide +kernel
lemma edge11_1121 : okStep bank11 1 1 2 1 = true := by decide +kernel
lemma edge11_1122 : okStep bank11 1 1 2 2 = true := by decide +kernel
lemma edge11_1130 : okStep bank11 1 1 3 0 = true := by decide +kernel
lemma edge11_1131 : okStep bank11 1 1 3 1 = true := by decide +kernel
lemma edge11_1140 : okStep bank11 1 1 4 0 = true := by decide +kernel
lemma edge11_1200 : okStep bank11 1 2 0 0 = true := by decide +kernel
lemma edge11_1201 : okStep bank11 1 2 0 1 = true := by decide +kernel
lemma edge11_1202 : okStep bank11 1 2 0 2 = true := by decide +kernel
lemma edge11_1203 : okStep bank11 1 2 0 3 = true := by decide +kernel
lemma edge11_1210 : okStep bank11 1 2 1 0 = true := by decide +kernel
lemma edge11_1211 : okStep bank11 1 2 1 1 = true := by decide +kernel
lemma edge11_1212 : okStep bank11 1 2 1 2 = true := by decide +kernel
lemma edge11_1220 : okStep bank11 1 2 2 0 = true := by decide +kernel
lemma edge11_1221 : okStep bank11 1 2 2 1 = true := by decide +kernel
lemma edge11_1230 : okStep bank11 1 2 3 0 = true := by decide +kernel
lemma edge11_1300 : okStep bank11 1 3 0 0 = true := by decide +kernel
lemma edge11_1301 : okStep bank11 1 3 0 1 = true := by decide +kernel
lemma edge11_1302 : okStep bank11 1 3 0 2 = true := by decide +kernel
lemma edge11_1310 : okStep bank11 1 3 1 0 = true := by decide +kernel
lemma edge11_1311 : okStep bank11 1 3 1 1 = true := by decide +kernel
lemma edge11_1320 : okStep bank11 1 3 2 0 = true := by decide +kernel
lemma edge11_1400 : okStep bank11 1 4 0 0 = true := by decide +kernel
lemma edge11_1401 : okStep bank11 1 4 0 1 = true := by decide +kernel
lemma edge11_1410 : okStep bank11 1 4 1 0 = true := by decide +kernel
lemma edge11_1500 : okStep bank11 1 5 0 0 = true := by decide +kernel
lemma edge11_2000 : okStep bank11 2 0 0 0 = true := by decide +kernel
lemma edge11_2001 : okStep bank11 2 0 0 1 = true := by decide +kernel
lemma edge11_2002 : okStep bank11 2 0 0 2 = true := by decide +kernel
lemma edge11_2003 : okStep bank11 2 0 0 3 = true := by decide +kernel
lemma edge11_2004 : okStep bank11 2 0 0 4 = true := by decide +kernel
lemma edge11_2010 : okStep bank11 2 0 1 0 = true := by decide +kernel
lemma edge11_2011 : okStep bank11 2 0 1 1 = true := by decide +kernel
lemma edge11_2012 : okStep bank11 2 0 1 2 = true := by decide +kernel
lemma edge11_2013 : okStep bank11 2 0 1 3 = true := by decide +kernel
lemma edge11_2020 : okStep bank11 2 0 2 0 = true := by decide +kernel
lemma edge11_2021 : okStep bank11 2 0 2 1 = true := by decide +kernel
lemma edge11_2022 : okStep bank11 2 0 2 2 = true := by decide +kernel
lemma edge11_2030 : okStep bank11 2 0 3 0 = true := by decide +kernel
lemma edge11_2031 : okStep bank11 2 0 3 1 = true := by decide +kernel
lemma edge11_2040 : okStep bank11 2 0 4 0 = true := by decide +kernel
lemma edge11_2100 : okStep bank11 2 1 0 0 = true := by decide +kernel
lemma edge11_2101 : okStep bank11 2 1 0 1 = true := by decide +kernel
lemma edge11_2102 : okStep bank11 2 1 0 2 = true := by decide +kernel
lemma edge11_2103 : okStep bank11 2 1 0 3 = true := by decide +kernel
lemma edge11_2110 : okStep bank11 2 1 1 0 = true := by decide +kernel
lemma edge11_2111 : okStep bank11 2 1 1 1 = true := by decide +kernel
lemma edge11_2112 : okStep bank11 2 1 1 2 = true := by decide +kernel
lemma edge11_2120 : okStep bank11 2 1 2 0 = true := by decide +kernel
lemma edge11_2121 : okStep bank11 2 1 2 1 = true := by decide +kernel
lemma edge11_2130 : okStep bank11 2 1 3 0 = true := by decide +kernel
lemma edge11_2200 : okStep bank11 2 2 0 0 = true := by decide +kernel
lemma edge11_2201 : okStep bank11 2 2 0 1 = true := by decide +kernel
lemma edge11_2202 : okStep bank11 2 2 0 2 = true := by decide +kernel
lemma edge11_2210 : okStep bank11 2 2 1 0 = true := by decide +kernel
lemma edge11_2211 : okStep bank11 2 2 1 1 = true := by decide +kernel
lemma edge11_2220 : okStep bank11 2 2 2 0 = true := by decide +kernel
lemma edge11_2300 : okStep bank11 2 3 0 0 = true := by decide +kernel
lemma edge11_2301 : okStep bank11 2 3 0 1 = true := by decide +kernel
lemma edge11_2310 : okStep bank11 2 3 1 0 = true := by decide +kernel
lemma edge11_2400 : okStep bank11 2 4 0 0 = true := by decide +kernel
lemma edge11_3000 : okStep bank11 3 0 0 0 = true := by decide +kernel
lemma edge11_3001 : okStep bank11 3 0 0 1 = true := by decide +kernel
lemma edge11_3002 : okStep bank11 3 0 0 2 = true := by decide +kernel
lemma edge11_3003 : okStep bank11 3 0 0 3 = true := by decide +kernel
lemma edge11_3010 : okStep bank11 3 0 1 0 = true := by decide +kernel
lemma edge11_3011 : okStep bank11 3 0 1 1 = true := by decide +kernel
lemma edge11_3012 : okStep bank11 3 0 1 2 = true := by decide +kernel
lemma edge11_3020 : okStep bank11 3 0 2 0 = true := by decide +kernel
lemma edge11_3021 : okStep bank11 3 0 2 1 = true := by decide +kernel
lemma edge11_3030 : okStep bank11 3 0 3 0 = true := by decide +kernel
lemma edge11_3100 : okStep bank11 3 1 0 0 = true := by decide +kernel
lemma edge11_3101 : okStep bank11 3 1 0 1 = true := by decide +kernel
lemma edge11_3102 : okStep bank11 3 1 0 2 = true := by decide +kernel
lemma edge11_3110 : okStep bank11 3 1 1 0 = true := by decide +kernel
lemma edge11_3111 : okStep bank11 3 1 1 1 = true := by decide +kernel
lemma edge11_3120 : okStep bank11 3 1 2 0 = true := by decide +kernel
lemma edge11_3200 : okStep bank11 3 2 0 0 = true := by decide +kernel
lemma edge11_3201 : okStep bank11 3 2 0 1 = true := by decide +kernel
lemma edge11_3210 : okStep bank11 3 2 1 0 = true := by decide +kernel
lemma edge11_3300 : okStep bank11 3 3 0 0 = true := by decide +kernel
lemma edge11_4000 : okStep bank11 4 0 0 0 = true := by decide +kernel
lemma edge11_4001 : okStep bank11 4 0 0 1 = true := by decide +kernel
lemma edge11_4002 : okStep bank11 4 0 0 2 = true := by decide +kernel
lemma edge11_4010 : okStep bank11 4 0 1 0 = true := by decide +kernel
lemma edge11_4011 : okStep bank11 4 0 1 1 = true := by decide +kernel
lemma edge11_4020 : okStep bank11 4 0 2 0 = true := by decide +kernel
lemma edge11_4100 : okStep bank11 4 1 0 0 = true := by decide +kernel
lemma edge11_4101 : okStep bank11 4 1 0 1 = true := by decide +kernel
lemma edge11_4110 : okStep bank11 4 1 1 0 = true := by decide +kernel
lemma edge11_4200 : okStep bank11 4 2 0 0 = true := by decide +kernel
lemma edge11_5000 : okStep bank11 5 0 0 0 = true := by decide +kernel
lemma edge11_5001 : okStep bank11 5 0 0 1 = true := by decide +kernel
lemma edge11_5010 : okStep bank11 5 0 1 0 = true := by decide +kernel
lemma edge11_5100 : okStep bank11 5 1 0 0 = true := by decide +kernel
lemma edge11_6000 : okStep bank11 6 0 0 0 = true := by decide +kernel
lemma tick11 : simplex (okStep bank11) = true :=
  pack_edges (okStep bank11)
    edge11_0000 edge11_0001 edge11_0002 edge11_0003 edge11_0004 edge11_0005 edge11_0006
    edge11_0010 edge11_0011 edge11_0012 edge11_0013 edge11_0014 edge11_0015 edge11_0020
    edge11_0021 edge11_0022 edge11_0023 edge11_0024 edge11_0030 edge11_0031 edge11_0032
    edge11_0033 edge11_0040 edge11_0041 edge11_0042 edge11_0050 edge11_0051 edge11_0060
    edge11_0100 edge11_0101 edge11_0102 edge11_0103 edge11_0104 edge11_0105 edge11_0110
    edge11_0111 edge11_0112 edge11_0113 edge11_0114 edge11_0120 edge11_0121 edge11_0122
    edge11_0123 edge11_0130 edge11_0131 edge11_0132 edge11_0140 edge11_0141 edge11_0150
    edge11_0200 edge11_0201 edge11_0202 edge11_0203 edge11_0204 edge11_0210 edge11_0211
    edge11_0212 edge11_0213 edge11_0220 edge11_0221 edge11_0222 edge11_0230 edge11_0231
    edge11_0240 edge11_0300 edge11_0301 edge11_0302 edge11_0303 edge11_0310 edge11_0311
    edge11_0312 edge11_0320 edge11_0321 edge11_0330 edge11_0400 edge11_0401 edge11_0402
    edge11_0410 edge11_0411 edge11_0420 edge11_0500 edge11_0501 edge11_0510 edge11_0600
    edge11_1000 edge11_1001 edge11_1002 edge11_1003 edge11_1004 edge11_1005 edge11_1010
    edge11_1011 edge11_1012 edge11_1013 edge11_1014 edge11_1020 edge11_1021 edge11_1022
    edge11_1023 edge11_1030 edge11_1031 edge11_1032 edge11_1040 edge11_1041 edge11_1050
    edge11_1100 edge11_1101 edge11_1102 edge11_1103 edge11_1104 edge11_1110 edge11_1111
    edge11_1112 edge11_1113 edge11_1120 edge11_1121 edge11_1122 edge11_1130 edge11_1131
    edge11_1140 edge11_1200 edge11_1201 edge11_1202 edge11_1203 edge11_1210 edge11_1211
    edge11_1212 edge11_1220 edge11_1221 edge11_1230 edge11_1300 edge11_1301 edge11_1302
    edge11_1310 edge11_1311 edge11_1320 edge11_1400 edge11_1401 edge11_1410 edge11_1500
    edge11_2000 edge11_2001 edge11_2002 edge11_2003 edge11_2004 edge11_2010 edge11_2011
    edge11_2012 edge11_2013 edge11_2020 edge11_2021 edge11_2022 edge11_2030 edge11_2031
    edge11_2040 edge11_2100 edge11_2101 edge11_2102 edge11_2103 edge11_2110 edge11_2111
    edge11_2112 edge11_2120 edge11_2121 edge11_2130 edge11_2200 edge11_2201 edge11_2202
    edge11_2210 edge11_2211 edge11_2220 edge11_2300 edge11_2301 edge11_2310 edge11_2400
    edge11_3000 edge11_3001 edge11_3002 edge11_3003 edge11_3010 edge11_3011 edge11_3012
    edge11_3020 edge11_3021 edge11_3030 edge11_3100 edge11_3101 edge11_3102 edge11_3110
    edge11_3111 edge11_3120 edge11_3200 edge11_3201 edge11_3210 edge11_3300 edge11_4000
    edge11_4001 edge11_4002 edge11_4010 edge11_4011 edge11_4020 edge11_4100 edge11_4101
    edge11_4110 edge11_4200 edge11_5000 edge11_5001 edge11_5010 edge11_5100 edge11_6000
theorem good11 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F11) :=
  proves short11 tiny_pay11 tiny_extra11 pass11 tick11 l hl
lemma edge02_0000 : okStep bank02 0 0 0 0 = true := by decide +kernel
lemma edge02_0001 : okStep bank02 0 0 0 1 = true := by decide +kernel
lemma edge02_0002 : okStep bank02 0 0 0 2 = true := by decide +kernel
lemma edge02_0003 : okStep bank02 0 0 0 3 = true := by decide +kernel
lemma edge02_0004 : okStep bank02 0 0 0 4 = true := by decide +kernel
lemma edge02_0005 : okStep bank02 0 0 0 5 = true := by decide +kernel
lemma edge02_0006 : okStep bank02 0 0 0 6 = true := by decide +kernel
lemma edge02_0010 : okStep bank02 0 0 1 0 = true := by decide +kernel
lemma edge02_0011 : okStep bank02 0 0 1 1 = true := by decide +kernel
lemma edge02_0012 : okStep bank02 0 0 1 2 = true := by decide +kernel
lemma edge02_0013 : okStep bank02 0 0 1 3 = true := by decide +kernel
lemma edge02_0014 : okStep bank02 0 0 1 4 = true := by decide +kernel
lemma edge02_0015 : okStep bank02 0 0 1 5 = true := by decide +kernel
lemma edge02_0020 : okStep bank02 0 0 2 0 = true := by decide +kernel
lemma edge02_0021 : okStep bank02 0 0 2 1 = true := by decide +kernel
lemma edge02_0022 : okStep bank02 0 0 2 2 = true := by decide +kernel
lemma edge02_0023 : okStep bank02 0 0 2 3 = true := by decide +kernel
lemma edge02_0024 : okStep bank02 0 0 2 4 = true := by decide +kernel
lemma edge02_0030 : okStep bank02 0 0 3 0 = true := by decide +kernel
lemma edge02_0031 : okStep bank02 0 0 3 1 = true := by decide +kernel
lemma edge02_0032 : okStep bank02 0 0 3 2 = true := by decide +kernel
lemma edge02_0033 : okStep bank02 0 0 3 3 = true := by decide +kernel
lemma edge02_0040 : okStep bank02 0 0 4 0 = true := by decide +kernel
lemma edge02_0041 : okStep bank02 0 0 4 1 = true := by decide +kernel
lemma edge02_0042 : okStep bank02 0 0 4 2 = true := by decide +kernel
lemma edge02_0050 : okStep bank02 0 0 5 0 = true := by decide +kernel
lemma edge02_0051 : okStep bank02 0 0 5 1 = true := by decide +kernel
lemma edge02_0060 : okStep bank02 0 0 6 0 = true := by decide +kernel
lemma edge02_0100 : okStep bank02 0 1 0 0 = true := by decide +kernel
lemma edge02_0101 : okStep bank02 0 1 0 1 = true := by decide +kernel
lemma edge02_0102 : okStep bank02 0 1 0 2 = true := by decide +kernel
lemma edge02_0103 : okStep bank02 0 1 0 3 = true := by decide +kernel
lemma edge02_0104 : okStep bank02 0 1 0 4 = true := by decide +kernel
lemma edge02_0105 : okStep bank02 0 1 0 5 = true := by decide +kernel
lemma edge02_0110 : okStep bank02 0 1 1 0 = true := by decide +kernel
lemma edge02_0111 : okStep bank02 0 1 1 1 = true := by decide +kernel
lemma edge02_0112 : okStep bank02 0 1 1 2 = true := by decide +kernel
lemma edge02_0113 : okStep bank02 0 1 1 3 = true := by decide +kernel
lemma edge02_0114 : okStep bank02 0 1 1 4 = true := by decide +kernel
lemma edge02_0120 : okStep bank02 0 1 2 0 = true := by decide +kernel
lemma edge02_0121 : okStep bank02 0 1 2 1 = true := by decide +kernel
lemma edge02_0122 : okStep bank02 0 1 2 2 = true := by decide +kernel
lemma edge02_0123 : okStep bank02 0 1 2 3 = true := by decide +kernel
lemma edge02_0130 : okStep bank02 0 1 3 0 = true := by decide +kernel
lemma edge02_0131 : okStep bank02 0 1 3 1 = true := by decide +kernel
lemma edge02_0132 : okStep bank02 0 1 3 2 = true := by decide +kernel
lemma edge02_0140 : okStep bank02 0 1 4 0 = true := by decide +kernel
lemma edge02_0141 : okStep bank02 0 1 4 1 = true := by decide +kernel
lemma edge02_0150 : okStep bank02 0 1 5 0 = true := by decide +kernel
lemma edge02_0200 : okStep bank02 0 2 0 0 = true := by decide +kernel
lemma edge02_0201 : okStep bank02 0 2 0 1 = true := by decide +kernel
lemma edge02_0202 : okStep bank02 0 2 0 2 = true := by decide +kernel
lemma edge02_0203 : okStep bank02 0 2 0 3 = true := by decide +kernel
lemma edge02_0204 : okStep bank02 0 2 0 4 = true := by decide +kernel
lemma edge02_0210 : okStep bank02 0 2 1 0 = true := by decide +kernel
lemma edge02_0211 : okStep bank02 0 2 1 1 = true := by decide +kernel
lemma edge02_0212 : okStep bank02 0 2 1 2 = true := by decide +kernel
lemma edge02_0213 : okStep bank02 0 2 1 3 = true := by decide +kernel
lemma edge02_0220 : okStep bank02 0 2 2 0 = true := by decide +kernel
lemma edge02_0221 : okStep bank02 0 2 2 1 = true := by decide +kernel
lemma edge02_0222 : okStep bank02 0 2 2 2 = true := by decide +kernel
lemma edge02_0230 : okStep bank02 0 2 3 0 = true := by decide +kernel
lemma edge02_0231 : okStep bank02 0 2 3 1 = true := by decide +kernel
lemma edge02_0240 : okStep bank02 0 2 4 0 = true := by decide +kernel
lemma edge02_0300 : okStep bank02 0 3 0 0 = true := by decide +kernel
lemma edge02_0301 : okStep bank02 0 3 0 1 = true := by decide +kernel
lemma edge02_0302 : okStep bank02 0 3 0 2 = true := by decide +kernel
lemma edge02_0303 : okStep bank02 0 3 0 3 = true := by decide +kernel
lemma edge02_0310 : okStep bank02 0 3 1 0 = true := by decide +kernel
lemma edge02_0311 : okStep bank02 0 3 1 1 = true := by decide +kernel
lemma edge02_0312 : okStep bank02 0 3 1 2 = true := by decide +kernel
lemma edge02_0320 : okStep bank02 0 3 2 0 = true := by decide +kernel
lemma edge02_0321 : okStep bank02 0 3 2 1 = true := by decide +kernel
lemma edge02_0330 : okStep bank02 0 3 3 0 = true := by decide +kernel
lemma edge02_0400 : okStep bank02 0 4 0 0 = true := by decide +kernel
lemma edge02_0401 : okStep bank02 0 4 0 1 = true := by decide +kernel
lemma edge02_0402 : okStep bank02 0 4 0 2 = true := by decide +kernel
lemma edge02_0410 : okStep bank02 0 4 1 0 = true := by decide +kernel
lemma edge02_0411 : okStep bank02 0 4 1 1 = true := by decide +kernel
lemma edge02_0420 : okStep bank02 0 4 2 0 = true := by decide +kernel
lemma edge02_0500 : okStep bank02 0 5 0 0 = true := by decide +kernel
lemma edge02_0501 : okStep bank02 0 5 0 1 = true := by decide +kernel
lemma edge02_0510 : okStep bank02 0 5 1 0 = true := by decide +kernel
lemma edge02_0600 : okStep bank02 0 6 0 0 = true := by decide +kernel
lemma edge02_1000 : okStep bank02 1 0 0 0 = true := by decide +kernel
lemma edge02_1001 : okStep bank02 1 0 0 1 = true := by decide +kernel
lemma edge02_1002 : okStep bank02 1 0 0 2 = true := by decide +kernel
lemma edge02_1003 : okStep bank02 1 0 0 3 = true := by decide +kernel
lemma edge02_1004 : okStep bank02 1 0 0 4 = true := by decide +kernel
lemma edge02_1005 : okStep bank02 1 0 0 5 = true := by decide +kernel
lemma edge02_1010 : okStep bank02 1 0 1 0 = true := by decide +kernel
lemma edge02_1011 : okStep bank02 1 0 1 1 = true := by decide +kernel
lemma edge02_1012 : okStep bank02 1 0 1 2 = true := by decide +kernel
lemma edge02_1013 : okStep bank02 1 0 1 3 = true := by decide +kernel
lemma edge02_1014 : okStep bank02 1 0 1 4 = true := by decide +kernel
lemma edge02_1020 : okStep bank02 1 0 2 0 = true := by decide +kernel
lemma edge02_1021 : okStep bank02 1 0 2 1 = true := by decide +kernel
lemma edge02_1022 : okStep bank02 1 0 2 2 = true := by decide +kernel
lemma edge02_1023 : okStep bank02 1 0 2 3 = true := by decide +kernel
lemma edge02_1030 : okStep bank02 1 0 3 0 = true := by decide +kernel
lemma edge02_1031 : okStep bank02 1 0 3 1 = true := by decide +kernel
lemma edge02_1032 : okStep bank02 1 0 3 2 = true := by decide +kernel
lemma edge02_1040 : okStep bank02 1 0 4 0 = true := by decide +kernel
lemma edge02_1041 : okStep bank02 1 0 4 1 = true := by decide +kernel
lemma edge02_1050 : okStep bank02 1 0 5 0 = true := by decide +kernel
lemma edge02_1100 : okStep bank02 1 1 0 0 = true := by decide +kernel
lemma edge02_1101 : okStep bank02 1 1 0 1 = true := by decide +kernel
lemma edge02_1102 : okStep bank02 1 1 0 2 = true := by decide +kernel
lemma edge02_1103 : okStep bank02 1 1 0 3 = true := by decide +kernel
lemma edge02_1104 : okStep bank02 1 1 0 4 = true := by decide +kernel
lemma edge02_1110 : okStep bank02 1 1 1 0 = true := by decide +kernel
lemma edge02_1111 : okStep bank02 1 1 1 1 = true := by decide +kernel
lemma edge02_1112 : okStep bank02 1 1 1 2 = true := by decide +kernel
lemma edge02_1113 : okStep bank02 1 1 1 3 = true := by decide +kernel
lemma edge02_1120 : okStep bank02 1 1 2 0 = true := by decide +kernel
lemma edge02_1121 : okStep bank02 1 1 2 1 = true := by decide +kernel
lemma edge02_1122 : okStep bank02 1 1 2 2 = true := by decide +kernel
lemma edge02_1130 : okStep bank02 1 1 3 0 = true := by decide +kernel
lemma edge02_1131 : okStep bank02 1 1 3 1 = true := by decide +kernel
lemma edge02_1140 : okStep bank02 1 1 4 0 = true := by decide +kernel
lemma edge02_1200 : okStep bank02 1 2 0 0 = true := by decide +kernel
lemma edge02_1201 : okStep bank02 1 2 0 1 = true := by decide +kernel
lemma edge02_1202 : okStep bank02 1 2 0 2 = true := by decide +kernel
lemma edge02_1203 : okStep bank02 1 2 0 3 = true := by decide +kernel
lemma edge02_1210 : okStep bank02 1 2 1 0 = true := by decide +kernel
lemma edge02_1211 : okStep bank02 1 2 1 1 = true := by decide +kernel
lemma edge02_1212 : okStep bank02 1 2 1 2 = true := by decide +kernel
lemma edge02_1220 : okStep bank02 1 2 2 0 = true := by decide +kernel
lemma edge02_1221 : okStep bank02 1 2 2 1 = true := by decide +kernel
lemma edge02_1230 : okStep bank02 1 2 3 0 = true := by decide +kernel
lemma edge02_1300 : okStep bank02 1 3 0 0 = true := by decide +kernel
lemma edge02_1301 : okStep bank02 1 3 0 1 = true := by decide +kernel
lemma edge02_1302 : okStep bank02 1 3 0 2 = true := by decide +kernel
lemma edge02_1310 : okStep bank02 1 3 1 0 = true := by decide +kernel
lemma edge02_1311 : okStep bank02 1 3 1 1 = true := by decide +kernel
lemma edge02_1320 : okStep bank02 1 3 2 0 = true := by decide +kernel
lemma edge02_1400 : okStep bank02 1 4 0 0 = true := by decide +kernel
lemma edge02_1401 : okStep bank02 1 4 0 1 = true := by decide +kernel
lemma edge02_1410 : okStep bank02 1 4 1 0 = true := by decide +kernel
lemma edge02_1500 : okStep bank02 1 5 0 0 = true := by decide +kernel
lemma edge02_2000 : okStep bank02 2 0 0 0 = true := by decide +kernel
lemma edge02_2001 : okStep bank02 2 0 0 1 = true := by decide +kernel
lemma edge02_2002 : okStep bank02 2 0 0 2 = true := by decide +kernel
lemma edge02_2003 : okStep bank02 2 0 0 3 = true := by decide +kernel
lemma edge02_2004 : okStep bank02 2 0 0 4 = true := by decide +kernel
lemma edge02_2010 : okStep bank02 2 0 1 0 = true := by decide +kernel
lemma edge02_2011 : okStep bank02 2 0 1 1 = true := by decide +kernel
lemma edge02_2012 : okStep bank02 2 0 1 2 = true := by decide +kernel
lemma edge02_2013 : okStep bank02 2 0 1 3 = true := by decide +kernel
lemma edge02_2020 : okStep bank02 2 0 2 0 = true := by decide +kernel
lemma edge02_2021 : okStep bank02 2 0 2 1 = true := by decide +kernel
lemma edge02_2022 : okStep bank02 2 0 2 2 = true := by decide +kernel
lemma edge02_2030 : okStep bank02 2 0 3 0 = true := by decide +kernel
lemma edge02_2031 : okStep bank02 2 0 3 1 = true := by decide +kernel
lemma edge02_2040 : okStep bank02 2 0 4 0 = true := by decide +kernel
lemma edge02_2100 : okStep bank02 2 1 0 0 = true := by decide +kernel
lemma edge02_2101 : okStep bank02 2 1 0 1 = true := by decide +kernel
lemma edge02_2102 : okStep bank02 2 1 0 2 = true := by decide +kernel
lemma edge02_2103 : okStep bank02 2 1 0 3 = true := by decide +kernel
lemma edge02_2110 : okStep bank02 2 1 1 0 = true := by decide +kernel
lemma edge02_2111 : okStep bank02 2 1 1 1 = true := by decide +kernel
lemma edge02_2112 : okStep bank02 2 1 1 2 = true := by decide +kernel
lemma edge02_2120 : okStep bank02 2 1 2 0 = true := by decide +kernel
lemma edge02_2121 : okStep bank02 2 1 2 1 = true := by decide +kernel
lemma edge02_2130 : okStep bank02 2 1 3 0 = true := by decide +kernel
lemma edge02_2200 : okStep bank02 2 2 0 0 = true := by decide +kernel
lemma edge02_2201 : okStep bank02 2 2 0 1 = true := by decide +kernel
lemma edge02_2202 : okStep bank02 2 2 0 2 = true := by decide +kernel
lemma edge02_2210 : okStep bank02 2 2 1 0 = true := by decide +kernel
lemma edge02_2211 : okStep bank02 2 2 1 1 = true := by decide +kernel
lemma edge02_2220 : okStep bank02 2 2 2 0 = true := by decide +kernel
lemma edge02_2300 : okStep bank02 2 3 0 0 = true := by decide +kernel
lemma edge02_2301 : okStep bank02 2 3 0 1 = true := by decide +kernel
lemma edge02_2310 : okStep bank02 2 3 1 0 = true := by decide +kernel
lemma edge02_2400 : okStep bank02 2 4 0 0 = true := by decide +kernel
lemma edge02_3000 : okStep bank02 3 0 0 0 = true := by decide +kernel
lemma edge02_3001 : okStep bank02 3 0 0 1 = true := by decide +kernel
lemma edge02_3002 : okStep bank02 3 0 0 2 = true := by decide +kernel
lemma edge02_3003 : okStep bank02 3 0 0 3 = true := by decide +kernel
lemma edge02_3010 : okStep bank02 3 0 1 0 = true := by decide +kernel
lemma edge02_3011 : okStep bank02 3 0 1 1 = true := by decide +kernel
lemma edge02_3012 : okStep bank02 3 0 1 2 = true := by decide +kernel
lemma edge02_3020 : okStep bank02 3 0 2 0 = true := by decide +kernel
lemma edge02_3021 : okStep bank02 3 0 2 1 = true := by decide +kernel
lemma edge02_3030 : okStep bank02 3 0 3 0 = true := by decide +kernel
lemma edge02_3100 : okStep bank02 3 1 0 0 = true := by decide +kernel
lemma edge02_3101 : okStep bank02 3 1 0 1 = true := by decide +kernel
lemma edge02_3102 : okStep bank02 3 1 0 2 = true := by decide +kernel
lemma edge02_3110 : okStep bank02 3 1 1 0 = true := by decide +kernel
lemma edge02_3111 : okStep bank02 3 1 1 1 = true := by decide +kernel
lemma edge02_3120 : okStep bank02 3 1 2 0 = true := by decide +kernel
lemma edge02_3200 : okStep bank02 3 2 0 0 = true := by decide +kernel
lemma edge02_3201 : okStep bank02 3 2 0 1 = true := by decide +kernel
lemma edge02_3210 : okStep bank02 3 2 1 0 = true := by decide +kernel
lemma edge02_3300 : okStep bank02 3 3 0 0 = true := by decide +kernel
lemma edge02_4000 : okStep bank02 4 0 0 0 = true := by decide +kernel
lemma edge02_4001 : okStep bank02 4 0 0 1 = true := by decide +kernel
lemma edge02_4002 : okStep bank02 4 0 0 2 = true := by decide +kernel
lemma edge02_4010 : okStep bank02 4 0 1 0 = true := by decide +kernel
lemma edge02_4011 : okStep bank02 4 0 1 1 = true := by decide +kernel
lemma edge02_4020 : okStep bank02 4 0 2 0 = true := by decide +kernel
lemma edge02_4100 : okStep bank02 4 1 0 0 = true := by decide +kernel
lemma edge02_4101 : okStep bank02 4 1 0 1 = true := by decide +kernel
lemma edge02_4110 : okStep bank02 4 1 1 0 = true := by decide +kernel
lemma edge02_4200 : okStep bank02 4 2 0 0 = true := by decide +kernel
lemma edge02_5000 : okStep bank02 5 0 0 0 = true := by decide +kernel
lemma edge02_5001 : okStep bank02 5 0 0 1 = true := by decide +kernel
lemma edge02_5010 : okStep bank02 5 0 1 0 = true := by decide +kernel
lemma edge02_5100 : okStep bank02 5 1 0 0 = true := by decide +kernel
lemma edge02_6000 : okStep bank02 6 0 0 0 = true := by decide +kernel
lemma tick02 : simplex (okStep bank02) = true :=
  pack_edges (okStep bank02)
    edge02_0000 edge02_0001 edge02_0002 edge02_0003 edge02_0004 edge02_0005 edge02_0006
    edge02_0010 edge02_0011 edge02_0012 edge02_0013 edge02_0014 edge02_0015 edge02_0020
    edge02_0021 edge02_0022 edge02_0023 edge02_0024 edge02_0030 edge02_0031 edge02_0032
    edge02_0033 edge02_0040 edge02_0041 edge02_0042 edge02_0050 edge02_0051 edge02_0060
    edge02_0100 edge02_0101 edge02_0102 edge02_0103 edge02_0104 edge02_0105 edge02_0110
    edge02_0111 edge02_0112 edge02_0113 edge02_0114 edge02_0120 edge02_0121 edge02_0122
    edge02_0123 edge02_0130 edge02_0131 edge02_0132 edge02_0140 edge02_0141 edge02_0150
    edge02_0200 edge02_0201 edge02_0202 edge02_0203 edge02_0204 edge02_0210 edge02_0211
    edge02_0212 edge02_0213 edge02_0220 edge02_0221 edge02_0222 edge02_0230 edge02_0231
    edge02_0240 edge02_0300 edge02_0301 edge02_0302 edge02_0303 edge02_0310 edge02_0311
    edge02_0312 edge02_0320 edge02_0321 edge02_0330 edge02_0400 edge02_0401 edge02_0402
    edge02_0410 edge02_0411 edge02_0420 edge02_0500 edge02_0501 edge02_0510 edge02_0600
    edge02_1000 edge02_1001 edge02_1002 edge02_1003 edge02_1004 edge02_1005 edge02_1010
    edge02_1011 edge02_1012 edge02_1013 edge02_1014 edge02_1020 edge02_1021 edge02_1022
    edge02_1023 edge02_1030 edge02_1031 edge02_1032 edge02_1040 edge02_1041 edge02_1050
    edge02_1100 edge02_1101 edge02_1102 edge02_1103 edge02_1104 edge02_1110 edge02_1111
    edge02_1112 edge02_1113 edge02_1120 edge02_1121 edge02_1122 edge02_1130 edge02_1131
    edge02_1140 edge02_1200 edge02_1201 edge02_1202 edge02_1203 edge02_1210 edge02_1211
    edge02_1212 edge02_1220 edge02_1221 edge02_1230 edge02_1300 edge02_1301 edge02_1302
    edge02_1310 edge02_1311 edge02_1320 edge02_1400 edge02_1401 edge02_1410 edge02_1500
    edge02_2000 edge02_2001 edge02_2002 edge02_2003 edge02_2004 edge02_2010 edge02_2011
    edge02_2012 edge02_2013 edge02_2020 edge02_2021 edge02_2022 edge02_2030 edge02_2031
    edge02_2040 edge02_2100 edge02_2101 edge02_2102 edge02_2103 edge02_2110 edge02_2111
    edge02_2112 edge02_2120 edge02_2121 edge02_2130 edge02_2200 edge02_2201 edge02_2202
    edge02_2210 edge02_2211 edge02_2220 edge02_2300 edge02_2301 edge02_2310 edge02_2400
    edge02_3000 edge02_3001 edge02_3002 edge02_3003 edge02_3010 edge02_3011 edge02_3012
    edge02_3020 edge02_3021 edge02_3030 edge02_3100 edge02_3101 edge02_3102 edge02_3110
    edge02_3111 edge02_3120 edge02_3200 edge02_3201 edge02_3210 edge02_3300 edge02_4000
    edge02_4001 edge02_4002 edge02_4010 edge02_4011 edge02_4020 edge02_4100 edge02_4101
    edge02_4110 edge02_4200 edge02_5000 edge02_5001 edge02_5010 edge02_5100 edge02_6000
theorem good02 (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (eval (frame l) F02) :=
  proves short02 tiny_pay02 tiny_extra02 pass02 tick02 l hl
end DebSokal.Four.Fwd
