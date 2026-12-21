module

public import DebSokal.Certificate.Table

/-!
# Constant-term transitions with first index 1

Check all four successor identities by kernel computation for the 56 states with first
index 1 and remaining index sum at most 5.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
lemma chk1000 : check 1 0 0 0 = true := by decide +kernel
lemma chk1001 : check 1 0 0 1 = true := by decide +kernel
lemma chk1002 : check 1 0 0 2 = true := by decide +kernel
lemma chk1003 : check 1 0 0 3 = true := by decide +kernel
lemma chk1004 : check 1 0 0 4 = true := by decide +kernel
lemma chk1005 : check 1 0 0 5 = true := by decide +kernel
lemma chk1010 : check 1 0 1 0 = true := by decide +kernel
lemma chk1011 : check 1 0 1 1 = true := by decide +kernel
lemma chk1012 : check 1 0 1 2 = true := by decide +kernel
lemma chk1013 : check 1 0 1 3 = true := by decide +kernel
lemma chk1014 : check 1 0 1 4 = true := by decide +kernel
lemma chk1020 : check 1 0 2 0 = true := by decide +kernel
lemma chk1021 : check 1 0 2 1 = true := by decide +kernel
lemma chk1022 : check 1 0 2 2 = true := by decide +kernel
lemma chk1023 : check 1 0 2 3 = true := by decide +kernel
lemma chk1030 : check 1 0 3 0 = true := by decide +kernel
lemma chk1031 : check 1 0 3 1 = true := by decide +kernel
lemma chk1032 : check 1 0 3 2 = true := by decide +kernel
lemma chk1040 : check 1 0 4 0 = true := by decide +kernel
lemma chk1041 : check 1 0 4 1 = true := by decide +kernel
lemma chk1050 : check 1 0 5 0 = true := by decide +kernel
lemma chk1100 : check 1 1 0 0 = true := by decide +kernel
lemma chk1101 : check 1 1 0 1 = true := by decide +kernel
lemma chk1102 : check 1 1 0 2 = true := by decide +kernel
lemma chk1103 : check 1 1 0 3 = true := by decide +kernel
lemma chk1104 : check 1 1 0 4 = true := by decide +kernel
lemma chk1110 : check 1 1 1 0 = true := by decide +kernel
lemma chk1111 : check 1 1 1 1 = true := by decide +kernel
lemma chk1112 : check 1 1 1 2 = true := by decide +kernel
lemma chk1113 : check 1 1 1 3 = true := by decide +kernel
lemma chk1120 : check 1 1 2 0 = true := by decide +kernel
lemma chk1121 : check 1 1 2 1 = true := by decide +kernel
lemma chk1122 : check 1 1 2 2 = true := by decide +kernel
lemma chk1130 : check 1 1 3 0 = true := by decide +kernel
lemma chk1131 : check 1 1 3 1 = true := by decide +kernel
lemma chk1140 : check 1 1 4 0 = true := by decide +kernel
lemma chk1200 : check 1 2 0 0 = true := by decide +kernel
lemma chk1201 : check 1 2 0 1 = true := by decide +kernel
lemma chk1202 : check 1 2 0 2 = true := by decide +kernel
lemma chk1203 : check 1 2 0 3 = true := by decide +kernel
lemma chk1210 : check 1 2 1 0 = true := by decide +kernel
lemma chk1211 : check 1 2 1 1 = true := by decide +kernel
lemma chk1212 : check 1 2 1 2 = true := by decide +kernel
lemma chk1220 : check 1 2 2 0 = true := by decide +kernel
lemma chk1221 : check 1 2 2 1 = true := by decide +kernel
lemma chk1230 : check 1 2 3 0 = true := by decide +kernel
lemma chk1300 : check 1 3 0 0 = true := by decide +kernel
lemma chk1301 : check 1 3 0 1 = true := by decide +kernel
lemma chk1302 : check 1 3 0 2 = true := by decide +kernel
lemma chk1310 : check 1 3 1 0 = true := by decide +kernel
lemma chk1311 : check 1 3 1 1 = true := by decide +kernel
lemma chk1320 : check 1 3 2 0 = true := by decide +kernel
lemma chk1400 : check 1 4 0 0 = true := by decide +kernel
lemma chk1401 : check 1 4 0 1 = true := by decide +kernel
lemma chk1410 : check 1 4 1 0 = true := by decide +kernel
lemma chk1500 : check 1 5 0 0 = true := by decide +kernel
