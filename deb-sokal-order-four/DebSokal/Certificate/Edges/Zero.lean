module

public import DebSokal.Certificate.Table

/-!
# Constant-term transitions with first index 0

Check all four successor identities by kernel computation for the 84 states with first
index 0 and remaining index sum at most 6.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
lemma chk0000 : check 0 0 0 0 = true := by decide +kernel
lemma chk0001 : check 0 0 0 1 = true := by decide +kernel
lemma chk0002 : check 0 0 0 2 = true := by decide +kernel
lemma chk0003 : check 0 0 0 3 = true := by decide +kernel
lemma chk0004 : check 0 0 0 4 = true := by decide +kernel
lemma chk0005 : check 0 0 0 5 = true := by decide +kernel
lemma chk0006 : check 0 0 0 6 = true := by decide +kernel
lemma chk0010 : check 0 0 1 0 = true := by decide +kernel
lemma chk0011 : check 0 0 1 1 = true := by decide +kernel
lemma chk0012 : check 0 0 1 2 = true := by decide +kernel
lemma chk0013 : check 0 0 1 3 = true := by decide +kernel
lemma chk0014 : check 0 0 1 4 = true := by decide +kernel
lemma chk0015 : check 0 0 1 5 = true := by decide +kernel
lemma chk0020 : check 0 0 2 0 = true := by decide +kernel
lemma chk0021 : check 0 0 2 1 = true := by decide +kernel
lemma chk0022 : check 0 0 2 2 = true := by decide +kernel
lemma chk0023 : check 0 0 2 3 = true := by decide +kernel
lemma chk0024 : check 0 0 2 4 = true := by decide +kernel
lemma chk0030 : check 0 0 3 0 = true := by decide +kernel
lemma chk0031 : check 0 0 3 1 = true := by decide +kernel
lemma chk0032 : check 0 0 3 2 = true := by decide +kernel
lemma chk0033 : check 0 0 3 3 = true := by decide +kernel
lemma chk0040 : check 0 0 4 0 = true := by decide +kernel
lemma chk0041 : check 0 0 4 1 = true := by decide +kernel
lemma chk0042 : check 0 0 4 2 = true := by decide +kernel
lemma chk0050 : check 0 0 5 0 = true := by decide +kernel
lemma chk0051 : check 0 0 5 1 = true := by decide +kernel
lemma chk0060 : check 0 0 6 0 = true := by decide +kernel
lemma chk0100 : check 0 1 0 0 = true := by decide +kernel
lemma chk0101 : check 0 1 0 1 = true := by decide +kernel
lemma chk0102 : check 0 1 0 2 = true := by decide +kernel
lemma chk0103 : check 0 1 0 3 = true := by decide +kernel
lemma chk0104 : check 0 1 0 4 = true := by decide +kernel
lemma chk0105 : check 0 1 0 5 = true := by decide +kernel
lemma chk0110 : check 0 1 1 0 = true := by decide +kernel
lemma chk0111 : check 0 1 1 1 = true := by decide +kernel
lemma chk0112 : check 0 1 1 2 = true := by decide +kernel
lemma chk0113 : check 0 1 1 3 = true := by decide +kernel
lemma chk0114 : check 0 1 1 4 = true := by decide +kernel
lemma chk0120 : check 0 1 2 0 = true := by decide +kernel
lemma chk0121 : check 0 1 2 1 = true := by decide +kernel
lemma chk0122 : check 0 1 2 2 = true := by decide +kernel
lemma chk0123 : check 0 1 2 3 = true := by decide +kernel
lemma chk0130 : check 0 1 3 0 = true := by decide +kernel
lemma chk0131 : check 0 1 3 1 = true := by decide +kernel
lemma chk0132 : check 0 1 3 2 = true := by decide +kernel
lemma chk0140 : check 0 1 4 0 = true := by decide +kernel
lemma chk0141 : check 0 1 4 1 = true := by decide +kernel
lemma chk0150 : check 0 1 5 0 = true := by decide +kernel
lemma chk0200 : check 0 2 0 0 = true := by decide +kernel
lemma chk0201 : check 0 2 0 1 = true := by decide +kernel
lemma chk0202 : check 0 2 0 2 = true := by decide +kernel
lemma chk0203 : check 0 2 0 3 = true := by decide +kernel
lemma chk0204 : check 0 2 0 4 = true := by decide +kernel
lemma chk0210 : check 0 2 1 0 = true := by decide +kernel
lemma chk0211 : check 0 2 1 1 = true := by decide +kernel
lemma chk0212 : check 0 2 1 2 = true := by decide +kernel
lemma chk0213 : check 0 2 1 3 = true := by decide +kernel
lemma chk0220 : check 0 2 2 0 = true := by decide +kernel
lemma chk0221 : check 0 2 2 1 = true := by decide +kernel
lemma chk0222 : check 0 2 2 2 = true := by decide +kernel
lemma chk0230 : check 0 2 3 0 = true := by decide +kernel
lemma chk0231 : check 0 2 3 1 = true := by decide +kernel
lemma chk0240 : check 0 2 4 0 = true := by decide +kernel
lemma chk0300 : check 0 3 0 0 = true := by decide +kernel
lemma chk0301 : check 0 3 0 1 = true := by decide +kernel
lemma chk0302 : check 0 3 0 2 = true := by decide +kernel
lemma chk0303 : check 0 3 0 3 = true := by decide +kernel
lemma chk0310 : check 0 3 1 0 = true := by decide +kernel
lemma chk0311 : check 0 3 1 1 = true := by decide +kernel
lemma chk0312 : check 0 3 1 2 = true := by decide +kernel
lemma chk0320 : check 0 3 2 0 = true := by decide +kernel
lemma chk0321 : check 0 3 2 1 = true := by decide +kernel
lemma chk0330 : check 0 3 3 0 = true := by decide +kernel
lemma chk0400 : check 0 4 0 0 = true := by decide +kernel
lemma chk0401 : check 0 4 0 1 = true := by decide +kernel
lemma chk0402 : check 0 4 0 2 = true := by decide +kernel
lemma chk0410 : check 0 4 1 0 = true := by decide +kernel
lemma chk0411 : check 0 4 1 1 = true := by decide +kernel
lemma chk0420 : check 0 4 2 0 = true := by decide +kernel
lemma chk0500 : check 0 5 0 0 = true := by decide +kernel
lemma chk0501 : check 0 5 0 1 = true := by decide +kernel
lemma chk0510 : check 0 5 1 0 = true := by decide +kernel
lemma chk0600 : check 0 6 0 0 = true := by decide +kernel
