module

public import DebSokal.Certificate.Edges.Zero
public import DebSokal.Certificate.Edges.One
public import DebSokal.Certificate.Edges.Higher

/-!
# From finite transition checks to unrestricted indices

The seven slices in the three imported modules cover all 210 quadruples with sum at most six. The simplex
enumeration extracts the four successor identities at any one of them. At larger indices
the current and successor forms are empty, giving the same identities without further
checks.
-/

@[expose] public section

namespace DebSokal.Four
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def sweep (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => sweep f n && f n

def simplex (f : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  sweep (fun i => sweep (fun j => sweep (fun k => sweep (fun l =>
    f i j k l) (7-i-j-k)) (7-i-j)) (7-i)) 7

lemma at_sweep {f : ℕ → Bool} {n k : ℕ} (h : sweep f n = true) (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at h
    by_cases w : k=n
    · exact w.symm ▸ h.2
    exact ih h.1 (by omega)

lemma at_simplex {f} (h : simplex f = true) {i j k l : ℕ} (hs : i+j+k+l < 7) : f i j k l = true := by
  unfold simplex at h
  have h1 := at_sweep h (show i<7 by omega)
  have h2 := at_sweep h1 (show j<7-i by omega)
  have h3 := at_sweep h2 (show k<7-i-j by omega)
  exact at_sweep h3 (show l<7-i-j-k by omega)

lemma joinBool {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  by simp [ha,hb]

lemma pack_edges (f : ℕ → ℕ → ℕ → ℕ → Bool)
    (h0000 : f 0 0 0 0 = true)
    (h0001 : f 0 0 0 1 = true)
    (h0002 : f 0 0 0 2 = true)
    (h0003 : f 0 0 0 3 = true)
    (h0004 : f 0 0 0 4 = true)
    (h0005 : f 0 0 0 5 = true)
    (h0006 : f 0 0 0 6 = true)
    (h0010 : f 0 0 1 0 = true)
    (h0011 : f 0 0 1 1 = true)
    (h0012 : f 0 0 1 2 = true)
    (h0013 : f 0 0 1 3 = true)
    (h0014 : f 0 0 1 4 = true)
    (h0015 : f 0 0 1 5 = true)
    (h0020 : f 0 0 2 0 = true)
    (h0021 : f 0 0 2 1 = true)
    (h0022 : f 0 0 2 2 = true)
    (h0023 : f 0 0 2 3 = true)
    (h0024 : f 0 0 2 4 = true)
    (h0030 : f 0 0 3 0 = true)
    (h0031 : f 0 0 3 1 = true)
    (h0032 : f 0 0 3 2 = true)
    (h0033 : f 0 0 3 3 = true)
    (h0040 : f 0 0 4 0 = true)
    (h0041 : f 0 0 4 1 = true)
    (h0042 : f 0 0 4 2 = true)
    (h0050 : f 0 0 5 0 = true)
    (h0051 : f 0 0 5 1 = true)
    (h0060 : f 0 0 6 0 = true)
    (h0100 : f 0 1 0 0 = true)
    (h0101 : f 0 1 0 1 = true)
    (h0102 : f 0 1 0 2 = true)
    (h0103 : f 0 1 0 3 = true)
    (h0104 : f 0 1 0 4 = true)
    (h0105 : f 0 1 0 5 = true)
    (h0110 : f 0 1 1 0 = true)
    (h0111 : f 0 1 1 1 = true)
    (h0112 : f 0 1 1 2 = true)
    (h0113 : f 0 1 1 3 = true)
    (h0114 : f 0 1 1 4 = true)
    (h0120 : f 0 1 2 0 = true)
    (h0121 : f 0 1 2 1 = true)
    (h0122 : f 0 1 2 2 = true)
    (h0123 : f 0 1 2 3 = true)
    (h0130 : f 0 1 3 0 = true)
    (h0131 : f 0 1 3 1 = true)
    (h0132 : f 0 1 3 2 = true)
    (h0140 : f 0 1 4 0 = true)
    (h0141 : f 0 1 4 1 = true)
    (h0150 : f 0 1 5 0 = true)
    (h0200 : f 0 2 0 0 = true)
    (h0201 : f 0 2 0 1 = true)
    (h0202 : f 0 2 0 2 = true)
    (h0203 : f 0 2 0 3 = true)
    (h0204 : f 0 2 0 4 = true)
    (h0210 : f 0 2 1 0 = true)
    (h0211 : f 0 2 1 1 = true)
    (h0212 : f 0 2 1 2 = true)
    (h0213 : f 0 2 1 3 = true)
    (h0220 : f 0 2 2 0 = true)
    (h0221 : f 0 2 2 1 = true)
    (h0222 : f 0 2 2 2 = true)
    (h0230 : f 0 2 3 0 = true)
    (h0231 : f 0 2 3 1 = true)
    (h0240 : f 0 2 4 0 = true)
    (h0300 : f 0 3 0 0 = true)
    (h0301 : f 0 3 0 1 = true)
    (h0302 : f 0 3 0 2 = true)
    (h0303 : f 0 3 0 3 = true)
    (h0310 : f 0 3 1 0 = true)
    (h0311 : f 0 3 1 1 = true)
    (h0312 : f 0 3 1 2 = true)
    (h0320 : f 0 3 2 0 = true)
    (h0321 : f 0 3 2 1 = true)
    (h0330 : f 0 3 3 0 = true)
    (h0400 : f 0 4 0 0 = true)
    (h0401 : f 0 4 0 1 = true)
    (h0402 : f 0 4 0 2 = true)
    (h0410 : f 0 4 1 0 = true)
    (h0411 : f 0 4 1 1 = true)
    (h0420 : f 0 4 2 0 = true)
    (h0500 : f 0 5 0 0 = true)
    (h0501 : f 0 5 0 1 = true)
    (h0510 : f 0 5 1 0 = true)
    (h0600 : f 0 6 0 0 = true)
    (h1000 : f 1 0 0 0 = true)
    (h1001 : f 1 0 0 1 = true)
    (h1002 : f 1 0 0 2 = true)
    (h1003 : f 1 0 0 3 = true)
    (h1004 : f 1 0 0 4 = true)
    (h1005 : f 1 0 0 5 = true)
    (h1010 : f 1 0 1 0 = true)
    (h1011 : f 1 0 1 1 = true)
    (h1012 : f 1 0 1 2 = true)
    (h1013 : f 1 0 1 3 = true)
    (h1014 : f 1 0 1 4 = true)
    (h1020 : f 1 0 2 0 = true)
    (h1021 : f 1 0 2 1 = true)
    (h1022 : f 1 0 2 2 = true)
    (h1023 : f 1 0 2 3 = true)
    (h1030 : f 1 0 3 0 = true)
    (h1031 : f 1 0 3 1 = true)
    (h1032 : f 1 0 3 2 = true)
    (h1040 : f 1 0 4 0 = true)
    (h1041 : f 1 0 4 1 = true)
    (h1050 : f 1 0 5 0 = true)
    (h1100 : f 1 1 0 0 = true)
    (h1101 : f 1 1 0 1 = true)
    (h1102 : f 1 1 0 2 = true)
    (h1103 : f 1 1 0 3 = true)
    (h1104 : f 1 1 0 4 = true)
    (h1110 : f 1 1 1 0 = true)
    (h1111 : f 1 1 1 1 = true)
    (h1112 : f 1 1 1 2 = true)
    (h1113 : f 1 1 1 3 = true)
    (h1120 : f 1 1 2 0 = true)
    (h1121 : f 1 1 2 1 = true)
    (h1122 : f 1 1 2 2 = true)
    (h1130 : f 1 1 3 0 = true)
    (h1131 : f 1 1 3 1 = true)
    (h1140 : f 1 1 4 0 = true)
    (h1200 : f 1 2 0 0 = true)
    (h1201 : f 1 2 0 1 = true)
    (h1202 : f 1 2 0 2 = true)
    (h1203 : f 1 2 0 3 = true)
    (h1210 : f 1 2 1 0 = true)
    (h1211 : f 1 2 1 1 = true)
    (h1212 : f 1 2 1 2 = true)
    (h1220 : f 1 2 2 0 = true)
    (h1221 : f 1 2 2 1 = true)
    (h1230 : f 1 2 3 0 = true)
    (h1300 : f 1 3 0 0 = true)
    (h1301 : f 1 3 0 1 = true)
    (h1302 : f 1 3 0 2 = true)
    (h1310 : f 1 3 1 0 = true)
    (h1311 : f 1 3 1 1 = true)
    (h1320 : f 1 3 2 0 = true)
    (h1400 : f 1 4 0 0 = true)
    (h1401 : f 1 4 0 1 = true)
    (h1410 : f 1 4 1 0 = true)
    (h1500 : f 1 5 0 0 = true)
    (h2000 : f 2 0 0 0 = true)
    (h2001 : f 2 0 0 1 = true)
    (h2002 : f 2 0 0 2 = true)
    (h2003 : f 2 0 0 3 = true)
    (h2004 : f 2 0 0 4 = true)
    (h2010 : f 2 0 1 0 = true)
    (h2011 : f 2 0 1 1 = true)
    (h2012 : f 2 0 1 2 = true)
    (h2013 : f 2 0 1 3 = true)
    (h2020 : f 2 0 2 0 = true)
    (h2021 : f 2 0 2 1 = true)
    (h2022 : f 2 0 2 2 = true)
    (h2030 : f 2 0 3 0 = true)
    (h2031 : f 2 0 3 1 = true)
    (h2040 : f 2 0 4 0 = true)
    (h2100 : f 2 1 0 0 = true)
    (h2101 : f 2 1 0 1 = true)
    (h2102 : f 2 1 0 2 = true)
    (h2103 : f 2 1 0 3 = true)
    (h2110 : f 2 1 1 0 = true)
    (h2111 : f 2 1 1 1 = true)
    (h2112 : f 2 1 1 2 = true)
    (h2120 : f 2 1 2 0 = true)
    (h2121 : f 2 1 2 1 = true)
    (h2130 : f 2 1 3 0 = true)
    (h2200 : f 2 2 0 0 = true)
    (h2201 : f 2 2 0 1 = true)
    (h2202 : f 2 2 0 2 = true)
    (h2210 : f 2 2 1 0 = true)
    (h2211 : f 2 2 1 1 = true)
    (h2220 : f 2 2 2 0 = true)
    (h2300 : f 2 3 0 0 = true)
    (h2301 : f 2 3 0 1 = true)
    (h2310 : f 2 3 1 0 = true)
    (h2400 : f 2 4 0 0 = true)
    (h3000 : f 3 0 0 0 = true)
    (h3001 : f 3 0 0 1 = true)
    (h3002 : f 3 0 0 2 = true)
    (h3003 : f 3 0 0 3 = true)
    (h3010 : f 3 0 1 0 = true)
    (h3011 : f 3 0 1 1 = true)
    (h3012 : f 3 0 1 2 = true)
    (h3020 : f 3 0 2 0 = true)
    (h3021 : f 3 0 2 1 = true)
    (h3030 : f 3 0 3 0 = true)
    (h3100 : f 3 1 0 0 = true)
    (h3101 : f 3 1 0 1 = true)
    (h3102 : f 3 1 0 2 = true)
    (h3110 : f 3 1 1 0 = true)
    (h3111 : f 3 1 1 1 = true)
    (h3120 : f 3 1 2 0 = true)
    (h3200 : f 3 2 0 0 = true)
    (h3201 : f 3 2 0 1 = true)
    (h3210 : f 3 2 1 0 = true)
    (h3300 : f 3 3 0 0 = true)
    (h4000 : f 4 0 0 0 = true)
    (h4001 : f 4 0 0 1 = true)
    (h4002 : f 4 0 0 2 = true)
    (h4010 : f 4 0 1 0 = true)
    (h4011 : f 4 0 1 1 = true)
    (h4020 : f 4 0 2 0 = true)
    (h4100 : f 4 1 0 0 = true)
    (h4101 : f 4 1 0 1 = true)
    (h4110 : f 4 1 1 0 = true)
    (h4200 : f 4 2 0 0 = true)
    (h5000 : f 5 0 0 0 = true)
    (h5001 : f 5 0 0 1 = true)
    (h5010 : f 5 0 1 0 = true)
    (h5100 : f 5 1 0 0 = true)
    (h6000 : f 6 0 0 0 = true) : simplex f = true := by
  exact (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0000) h0001) h0002) h0003) h0004) h0005) h0006)) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0010) h0011) h0012) h0013) h0014) h0015)) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0020) h0021) h0022) h0023) h0024)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0030) h0031) h0032) h0033)) (joinBool (joinBool (joinBool (rfl : true = true) h0040) h0041) h0042)) (joinBool (joinBool (rfl : true = true) h0050) h0051)) (joinBool (rfl : true = true) h0060))) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0100) h0101) h0102) h0103) h0104) h0105)) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0110) h0111) h0112) h0113) h0114)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0120) h0121) h0122) h0123)) (joinBool (joinBool (joinBool (rfl : true = true) h0130) h0131) h0132)) (joinBool (joinBool (rfl : true = true) h0140) h0141)) (joinBool (rfl : true = true) h0150))) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0200) h0201) h0202) h0203) h0204)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0210) h0211) h0212) h0213)) (joinBool (joinBool (joinBool (rfl : true = true) h0220) h0221) h0222)) (joinBool (joinBool (rfl : true = true) h0230) h0231)) (joinBool (rfl : true = true) h0240))) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h0300) h0301) h0302) h0303)) (joinBool (joinBool (joinBool (rfl : true = true) h0310) h0311) h0312)) (joinBool (joinBool (rfl : true = true) h0320) h0321)) (joinBool (rfl : true = true) h0330))) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) h0400) h0401) h0402)) (joinBool (joinBool (rfl : true = true) h0410) h0411)) (joinBool (rfl : true = true) h0420))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h0500) h0501)) (joinBool (rfl : true = true) h0510))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h0600)))) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1000) h1001) h1002) h1003) h1004) h1005)) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1010) h1011) h1012) h1013) h1014)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1020) h1021) h1022) h1023)) (joinBool (joinBool (joinBool (rfl : true = true) h1030) h1031) h1032)) (joinBool (joinBool (rfl : true = true) h1040) h1041)) (joinBool (rfl : true = true) h1050))) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1100) h1101) h1102) h1103) h1104)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1110) h1111) h1112) h1113)) (joinBool (joinBool (joinBool (rfl : true = true) h1120) h1121) h1122)) (joinBool (joinBool (rfl : true = true) h1130) h1131)) (joinBool (rfl : true = true) h1140))) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h1200) h1201) h1202) h1203)) (joinBool (joinBool (joinBool (rfl : true = true) h1210) h1211) h1212)) (joinBool (joinBool (rfl : true = true) h1220) h1221)) (joinBool (rfl : true = true) h1230))) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) h1300) h1301) h1302)) (joinBool (joinBool (rfl : true = true) h1310) h1311)) (joinBool (rfl : true = true) h1320))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h1400) h1401)) (joinBool (rfl : true = true) h1410))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h1500)))) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h2000) h2001) h2002) h2003) h2004)) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h2010) h2011) h2012) h2013)) (joinBool (joinBool (joinBool (rfl : true = true) h2020) h2021) h2022)) (joinBool (joinBool (rfl : true = true) h2030) h2031)) (joinBool (rfl : true = true) h2040))) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h2100) h2101) h2102) h2103)) (joinBool (joinBool (joinBool (rfl : true = true) h2110) h2111) h2112)) (joinBool (joinBool (rfl : true = true) h2120) h2121)) (joinBool (rfl : true = true) h2130))) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) h2200) h2201) h2202)) (joinBool (joinBool (rfl : true = true) h2210) h2211)) (joinBool (rfl : true = true) h2220))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h2300) h2301)) (joinBool (rfl : true = true) h2310))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h2400)))) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (joinBool (rfl : true = true) h3000) h3001) h3002) h3003)) (joinBool (joinBool (joinBool (rfl : true = true) h3010) h3011) h3012)) (joinBool (joinBool (rfl : true = true) h3020) h3021)) (joinBool (rfl : true = true) h3030))) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) h3100) h3101) h3102)) (joinBool (joinBool (rfl : true = true) h3110) h3111)) (joinBool (rfl : true = true) h3120))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h3200) h3201)) (joinBool (rfl : true = true) h3210))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h3300)))) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (joinBool (rfl : true = true) h4000) h4001) h4002)) (joinBool (joinBool (rfl : true = true) h4010) h4011)) (joinBool (rfl : true = true) h4020))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h4100) h4101)) (joinBool (rfl : true = true) h4110))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h4200)))) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) (joinBool (joinBool (rfl : true = true) h5000) h5001)) (joinBool (rfl : true = true) h5010))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h5100)))) (joinBool (rfl : true = true) (joinBool (rfl : true = true) (joinBool (rfl : true = true) h6000))))

lemma all_edges : simplex check = true :=
  pack_edges check chk0000 chk0001 chk0002 chk0003 chk0004 chk0005 chk0006 chk0010 chk0011 chk0012 chk0013 chk0014 chk0015 chk0020 chk0021 chk0022 chk0023 chk0024 chk0030 chk0031 chk0032 chk0033 chk0040 chk0041 chk0042 chk0050 chk0051 chk0060 chk0100 chk0101 chk0102 chk0103 chk0104 chk0105 chk0110 chk0111 chk0112 chk0113 chk0114 chk0120 chk0121 chk0122 chk0123 chk0130 chk0131 chk0132 chk0140 chk0141 chk0150 chk0200 chk0201 chk0202 chk0203 chk0204 chk0210 chk0211 chk0212 chk0213 chk0220 chk0221 chk0222 chk0230 chk0231 chk0240 chk0300 chk0301 chk0302 chk0303 chk0310 chk0311 chk0312 chk0320 chk0321 chk0330 chk0400 chk0401 chk0402 chk0410 chk0411 chk0420 chk0500 chk0501 chk0510 chk0600 chk1000 chk1001 chk1002 chk1003 chk1004 chk1005 chk1010 chk1011 chk1012 chk1013 chk1014 chk1020 chk1021 chk1022 chk1023 chk1030 chk1031 chk1032 chk1040 chk1041 chk1050 chk1100 chk1101 chk1102 chk1103 chk1104 chk1110 chk1111 chk1112 chk1113 chk1120 chk1121 chk1122 chk1130 chk1131 chk1140 chk1200 chk1201 chk1202 chk1203 chk1210 chk1211 chk1212 chk1220 chk1221 chk1230 chk1300 chk1301 chk1302 chk1310 chk1311 chk1320 chk1400 chk1401 chk1410 chk1500 chk2000 chk2001 chk2002 chk2003 chk2004 chk2010 chk2011 chk2012 chk2013 chk2020 chk2021 chk2022 chk2030 chk2031 chk2040 chk2100 chk2101 chk2102 chk2103 chk2110 chk2111 chk2112 chk2120 chk2121 chk2130 chk2200 chk2201 chk2202 chk2210 chk2211 chk2220 chk2300 chk2301 chk2310 chk2400 chk3000 chk3001 chk3002 chk3003 chk3010 chk3011 chk3012 chk3020 chk3021 chk3030 chk3100 chk3101 chk3102 chk3110 chk3111 chk3120 chk3200 chk3201 chk3210 chk3300 chk4000 chk4001 chk4002 chk4010 chk4011 chk4020 chk4100 chk4101 chk4110 chk4200 chk5000 chk5001 chk5010 chk5100 chk6000

lemma table_empty {i j k l : ℕ} (h : 7 ≤ i+j+k+l) : table i j k l = [] := by
  unfold table; rw [ite_eq_right (by omega)]

theorem transitions (i j k l : ℕ) :
    (actOn 0 (table i j k l) = table (i+1) j k l ∧
      actOn 1 (table i j k l) = table i (j+1) k l) ∧
      actOn 2 (table i j k l) = table i j (k+1) l ∧
      actOn 3 (table i j k l) = table i j k (l+1) := by
  by_cases h : i+j+k+l < 7
  · have he := at_simplex all_edges h
    simp only [check,Bool.and_eq_true,beq_iff_eq] at he
    exact ⟨he.1.1,he.1.2,he.2⟩
  rw [table_empty (by omega : 7 ≤ i+j+k+l),
    table_empty (by omega : 7 ≤ i+1+j+k+l), table_empty (by omega : 7 ≤ i+(j+1)+k+l),
    table_empty (by omega : 7 ≤ i+j+(k+1)+l), table_empty (by omega : 7 ≤ i+j+k+(l+1))]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

end DebSokal.Four
