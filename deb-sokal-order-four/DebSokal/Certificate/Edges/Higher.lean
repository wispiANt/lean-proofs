module

public import DebSokal.Certificate.Table

/-!
# Constant-term transitions with first index at least two

These 70 quadruples complete the simplex of total degree at most six.
Each checks all four successor identities.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

lemma chk2000 : check 2 0 0 0 = true := by decide +kernel
lemma chk2001 : check 2 0 0 1 = true := by decide +kernel
lemma chk2002 : check 2 0 0 2 = true := by decide +kernel
lemma chk2003 : check 2 0 0 3 = true := by decide +kernel
lemma chk2004 : check 2 0 0 4 = true := by decide +kernel
lemma chk2010 : check 2 0 1 0 = true := by decide +kernel
lemma chk2011 : check 2 0 1 1 = true := by decide +kernel
lemma chk2012 : check 2 0 1 2 = true := by decide +kernel
lemma chk2013 : check 2 0 1 3 = true := by decide +kernel
lemma chk2020 : check 2 0 2 0 = true := by decide +kernel
lemma chk2021 : check 2 0 2 1 = true := by decide +kernel
lemma chk2022 : check 2 0 2 2 = true := by decide +kernel
lemma chk2030 : check 2 0 3 0 = true := by decide +kernel
lemma chk2031 : check 2 0 3 1 = true := by decide +kernel
lemma chk2040 : check 2 0 4 0 = true := by decide +kernel
lemma chk2100 : check 2 1 0 0 = true := by decide +kernel
lemma chk2101 : check 2 1 0 1 = true := by decide +kernel
lemma chk2102 : check 2 1 0 2 = true := by decide +kernel
lemma chk2103 : check 2 1 0 3 = true := by decide +kernel
lemma chk2110 : check 2 1 1 0 = true := by decide +kernel
lemma chk2111 : check 2 1 1 1 = true := by decide +kernel
lemma chk2112 : check 2 1 1 2 = true := by decide +kernel
lemma chk2120 : check 2 1 2 0 = true := by decide +kernel
lemma chk2121 : check 2 1 2 1 = true := by decide +kernel
lemma chk2130 : check 2 1 3 0 = true := by decide +kernel
lemma chk2200 : check 2 2 0 0 = true := by decide +kernel
lemma chk2201 : check 2 2 0 1 = true := by decide +kernel
lemma chk2202 : check 2 2 0 2 = true := by decide +kernel
lemma chk2210 : check 2 2 1 0 = true := by decide +kernel
lemma chk2211 : check 2 2 1 1 = true := by decide +kernel
lemma chk2220 : check 2 2 2 0 = true := by decide +kernel
lemma chk2300 : check 2 3 0 0 = true := by decide +kernel
lemma chk2301 : check 2 3 0 1 = true := by decide +kernel
lemma chk2310 : check 2 3 1 0 = true := by decide +kernel
lemma chk2400 : check 2 4 0 0 = true := by decide +kernel

lemma chk3000 : check 3 0 0 0 = true := by decide +kernel
lemma chk3001 : check 3 0 0 1 = true := by decide +kernel
lemma chk3002 : check 3 0 0 2 = true := by decide +kernel
lemma chk3003 : check 3 0 0 3 = true := by decide +kernel
lemma chk3010 : check 3 0 1 0 = true := by decide +kernel
lemma chk3011 : check 3 0 1 1 = true := by decide +kernel
lemma chk3012 : check 3 0 1 2 = true := by decide +kernel
lemma chk3020 : check 3 0 2 0 = true := by decide +kernel
lemma chk3021 : check 3 0 2 1 = true := by decide +kernel
lemma chk3030 : check 3 0 3 0 = true := by decide +kernel
lemma chk3100 : check 3 1 0 0 = true := by decide +kernel
lemma chk3101 : check 3 1 0 1 = true := by decide +kernel
lemma chk3102 : check 3 1 0 2 = true := by decide +kernel
lemma chk3110 : check 3 1 1 0 = true := by decide +kernel
lemma chk3111 : check 3 1 1 1 = true := by decide +kernel
lemma chk3120 : check 3 1 2 0 = true := by decide +kernel
lemma chk3200 : check 3 2 0 0 = true := by decide +kernel
lemma chk3201 : check 3 2 0 1 = true := by decide +kernel
lemma chk3210 : check 3 2 1 0 = true := by decide +kernel
lemma chk3300 : check 3 3 0 0 = true := by decide +kernel

lemma chk4000 : check 4 0 0 0 = true := by decide +kernel
lemma chk4001 : check 4 0 0 1 = true := by decide +kernel
lemma chk4002 : check 4 0 0 2 = true := by decide +kernel
lemma chk4010 : check 4 0 1 0 = true := by decide +kernel
lemma chk4011 : check 4 0 1 1 = true := by decide +kernel
lemma chk4020 : check 4 0 2 0 = true := by decide +kernel
lemma chk4100 : check 4 1 0 0 = true := by decide +kernel
lemma chk4101 : check 4 1 0 1 = true := by decide +kernel
lemma chk4110 : check 4 1 1 0 = true := by decide +kernel
lemma chk4200 : check 4 2 0 0 = true := by decide +kernel

lemma chk5000 : check 5 0 0 0 = true := by decide +kernel
lemma chk5001 : check 5 0 0 1 = true := by decide +kernel
lemma chk5010 : check 5 0 1 0 = true := by decide +kernel
lemma chk5100 : check 5 1 0 0 = true := by decide +kernel

lemma chk6000 : check 6 0 0 0 = true := by decide +kernel
