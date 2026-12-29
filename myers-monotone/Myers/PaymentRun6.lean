module

public import Myers.PaymentHalf
public import Myers.PaymentRun6_000
public import Myers.PaymentRun6_001
public import Myers.PaymentRun6_002
public import Myers.PaymentRun6_003
public import Myers.PaymentRun6_004
public import Myers.PaymentRun6_005
public import Myers.PaymentRun6_006
public import Myers.PaymentRun6_007
public import Myers.PaymentRun6_008
public import Myers.PaymentRun6_009
public import Myers.PaymentRun6_010
public import Myers.PaymentRun6_011
public import Myers.PaymentRun6_012
public import Myers.PaymentRun6_013
public import Myers.PaymentRun6_014
public import Myers.PaymentRun6_015
public import Myers.PaymentRun6_016
public import Myers.PaymentRun6_017
public import Myers.PaymentRun6_018
public import Myers.PaymentRun6_019
public import Myers.PaymentRun6_020
public import Myers.PaymentRun6_021
public import Myers.PaymentRun6_022
public import Myers.PaymentRun6_023
public import Myers.PaymentRun6_024
public import Myers.PaymentRun6_025
public import Myers.PaymentRun6_026
public import Myers.PaymentRun6_027
public import Myers.PaymentRun6_028
public import Myers.PaymentRun6_029
public import Myers.PaymentRun6_030
public import Myers.PaymentRun6_031
public import Myers.PaymentRun6_032
public import Myers.PaymentRun6_033
public import Myers.PaymentRun6_034
public import Myers.PaymentRun6_035
public import Myers.PaymentRun6_036
public import Myers.PaymentRun6_037
public import Myers.PaymentRun6_038
public import Myers.PaymentRun6_039
public import Myers.PaymentRun6_040
public import Myers.PaymentRun6_041
public import Myers.PaymentRun6_042
public import Myers.PaymentRun6_043
public import Myers.PaymentRun6_044
public import Myers.PaymentRun6_045
public import Myers.PaymentRun6_046
public import Myers.PaymentRun6_047
public import Myers.PaymentRun6_048
public import Myers.PaymentRun6_049
public import Myers.PaymentRun6_050
public import Myers.PaymentRun6_051
public import Myers.PaymentRun6_052
public import Myers.PaymentRun6_053
public import Myers.PaymentRun6_054
public import Myers.PaymentRun6_055
public import Myers.PaymentRun6_056
public import Myers.PaymentRun6_057
public import Myers.PaymentRun6_058
public import Myers.PaymentRun6_059
public import Myers.PaymentRun6_060
public import Myers.PaymentRun6_061

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem check_6 : Word.search 6 8 (Word.maxSize 6) 6 (terminal 6) = true := by
  apply Group.start
  · decide +kernel
  · apply Group.half (by decide)
    have result := (Group.append (Group.append (Group.append (Group.append pay6_0000 (Group.cut (d := 5) pay6_0001 (Group.append pay6_0002 pay6_0003))) pay6_0004) (Group.cut (d := 5) pay6_0005 (Group.append (Group.append (Group.append pay6_0006 (Group.cut (d := 4) pay6_0007 (Group.append (Group.append pay6_0008 pay6_0009) (Group.append pay6_0010 pay6_0011)))) (Group.cut (d := 4) pay6_0012 (Group.append (Group.append pay6_0013 (Group.cut (d := 3) pay6_0014 (Group.append (Group.append pay6_0015 (Group.cut (d := 2) pay6_0016 (Group.append (Group.append pay6_0017 (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0018 (Word.by_parts 12 pay6_0019 pay6_0020))) Group.empty)) (Group.append (Group.append pay6_0021 pay6_0022) pay6_0023)))) (Group.append (Group.cut (d := 2) pay6_0024 (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0025 (Word.by_parts 11 pay6_0026 pay6_0027))) Group.empty) (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0028 (Word.by_parts 12 pay6_0029 pay6_0030))) Group.empty)) (Group.append pay6_0031 pay6_0032))) (Group.append pay6_0033 pay6_0034))))) (Group.append (Group.cut (d := 3) pay6_0035 (Group.append (Group.append (Group.append pay6_0036 (Group.cut (d := 2) pay6_0037 (Group.append pay6_0038 pay6_0039))) (Group.cut (d := 2) pay6_0040 (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0041 (Word.by_parts 13 pay6_0042 pay6_0043))) pay6_0044) (Group.cut (d := 1) pay6_0045 (Group.append (Group.append (Group.append (Group.append pay6_0046 (Group.cut (d := 0) pay6_0047 (Group.append pay6_0048 pay6_0049))) (Group.append pay6_0050 pay6_0051)) (Group.append (Group.append pay6_0052 (Group.cut (d := 0) pay6_0053 pay6_0054)) (Group.append pay6_0055 pay6_0056))) (Group.append (Group.append pay6_0057 (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0058 (Word.by_parts 6 pay6_0059 pay6_0060))) pay6_0061)) (Group.append (Group.mk (Word.by_slots pay6_0062 (Word.by_parts 6 pay6_0063 pay6_0064))) (Group.append (Group.append pay6_0065 pay6_0066) (Group.append pay6_0067 pay6_0068))))))) (Group.append (Group.append pay6_0069 (Group.cut (d := 1) pay6_0070 (Group.append (Group.append (Group.append (Group.append pay6_0071 pay6_0072) pay6_0073) (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0074 (Word.by_parts 2 pay6_0075 (Word.by_parts 10 pay6_0076 pay6_0077)))) pay6_0078)) (Group.append (Group.append (Group.mk (Word.by_slots pay6_0079 (Word.by_parts 3 pay6_0080 (Word.by_parts 10 pay6_0081 pay6_0082)))) pay6_0083) (Group.append (Group.append pay6_0084 pay6_0085) pay6_0086))))) (Group.append (Group.append pay6_0087 (Group.cut (d := 1) pay6_0088 (Group.mk (Word.by_slots pay6_0089 (Word.by_parts 12 pay6_0090 pay6_0091))))) (Group.append (Group.cut (d := 1) pay6_0092 (Group.append pay6_0093 pay6_0094)) pay6_0095)))))) (Group.append (Group.cut (d := 2) pay6_0096 (Group.append (Group.append (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0097 (Word.by_parts 6 pay6_0098 pay6_0099))) pay6_0100) (Group.append (Group.cut (d := 1) pay6_0101 (Group.append (Group.append (Group.cut (d := 0) pay6_0102 pay6_0103) (Group.append pay6_0104 pay6_0105)) (Group.append (Group.append pay6_0106 (Group.cut (d := 0) pay6_0107 pay6_0108)) pay6_0109))) pay6_0110)) (Group.cut (d := 1) pay6_0111 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0112 (Word.by_parts 5 pay6_0113 pay6_0114))) (Group.append pay6_0115 (Group.append pay6_0116 pay6_0117))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0118 (Word.by_parts 15 pay6_0119 pay6_0120))) (Group.append (Group.append (Group.append pay6_0121 pay6_0122) (Group.append pay6_0123 pay6_0124)) (Group.append (Group.append pay6_0125 pay6_0126) (Group.append pay6_0127 pay6_0128)))) (Group.append (Group.append pay6_0129 pay6_0130) pay6_0131))) (Group.append (Group.append (Group.cut (d := 0) pay6_0132 (Group.append (Group.append pay6_0133 pay6_0134) (Group.append pay6_0135 pay6_0136))) (Group.append (Group.append pay6_0137 pay6_0138) (Group.cut (d := 0) pay6_0139 (Group.append pay6_0140 pay6_0141)))) (Group.append (Group.cut (d := 0) pay6_0142 (Group.append pay6_0143 pay6_0144)) (Group.append (Group.cut (d := 0) pay6_0145 (Group.append (Group.append pay6_0146 pay6_0147) (Group.append pay6_0148 pay6_0149))) pay6_0150)))))) (Group.cut (d := 1) pay6_0151 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0152 (Word.by_parts 4 pay6_0153 pay6_0154))) (Group.append (Group.append pay6_0155 pay6_0156) (Group.append pay6_0157 pay6_0158))) (Group.cut (d := 0) pay6_0159 (Group.append (Group.append pay6_0160 pay6_0161) (Group.append pay6_0162 pay6_0163)))) (Group.append (Group.append (Group.append pay6_0164 (Group.cut (d := 0) pay6_0165 (Group.append pay6_0166 pay6_0167))) (Group.cut (d := 0) pay6_0168 (Group.append pay6_0169 pay6_0170))) (Group.append (Group.cut (d := 0) pay6_0171 (Group.append (Group.append pay6_0172 pay6_0173) (Group.append pay6_0174 pay6_0175))) pay6_0176))) (Group.append (Group.append (Group.append (Group.append (Group.cut (d := 0) pay6_0177 (Group.append pay6_0178 pay6_0179)) pay6_0180) (Group.append pay6_0181 pay6_0182)) (Group.append (Group.append pay6_0183 pay6_0184) (Group.cut (d := 0) pay6_0185 (Group.append pay6_0186 pay6_0187)))) (Group.append (Group.cut (d := 0) pay6_0188 (Group.append (Group.append pay6_0189 pay6_0190) (Group.append pay6_0191 pay6_0192))) (Group.append (Group.cut (d := 0) pay6_0193 (Group.append (Group.append pay6_0194 pay6_0195) (Group.append pay6_0196 pay6_0197))) pay6_0198)))))) (Group.append (Group.append (Group.append (Group.cut (d := 1) pay6_0199 (Group.append (Group.append pay6_0200 pay6_0201) (Group.append (Group.cut (d := 0) pay6_0202 pay6_0203) pay6_0204))) pay6_0205) (Group.cut (d := 1) pay6_0206 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0207 (Word.by_parts 3 pay6_0208 pay6_0209))) (Group.append (Group.append pay6_0210 pay6_0211) (Group.append pay6_0212 pay6_0213))) (Group.append pay6_0214 (Group.cut (d := 0) pay6_0215 (Group.append pay6_0216 pay6_0217)))) (Group.append (Group.cut (d := 0) pay6_0218 (Group.append pay6_0219 (Group.append pay6_0220 pay6_0221))) (Group.append (Group.cut (d := 0) pay6_0222 (Group.append (Group.append pay6_0223 pay6_0224) (Group.append pay6_0225 pay6_0226))) pay6_0227))))) (Group.append (Group.cut (d := 1) pay6_0228 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0229 (Word.by_parts 3 pay6_0230 pay6_0231))) (Group.append (Group.append pay6_0232 pay6_0233) (Group.append pay6_0234 pay6_0235))) (Group.append pay6_0236 (Group.cut (d := 0) pay6_0237 (Group.append pay6_0238 pay6_0239)))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0240 (Word.by_parts 12 pay6_0241 pay6_0242))) (Group.append (Group.append pay6_0243 pay6_0244) (Group.append pay6_0245 pay6_0246))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0247 (Word.by_parts 13 pay6_0248 pay6_0249))) (Group.append (Group.append pay6_0250 pay6_0251) (Group.append pay6_0252 pay6_0253))) pay6_0254)))) (Group.append (Group.append pay6_0255 (Group.cut (d := 1) pay6_0256 (Group.append (Group.append pay6_0257 pay6_0258) (Group.append pay6_0259 pay6_0260)))) (Group.append (Group.cut (d := 1) pay6_0261 (Group.append (Group.append (Group.mk (Word.by_slots pay6_0262 (Word.by_parts 9 pay6_0263 pay6_0264))) pay6_0265) (Group.append pay6_0266 (Group.append pay6_0267 pay6_0268)))) pay6_0269)))))) (Group.append (Group.append pay6_0270 (Group.cut (d := 2) pay6_0271 (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0272 (Word.by_parts 10 pay6_0273 pay6_0274))) (Group.mk (Word.by_slots pay6_0275 (Word.by_parts 12 pay6_0276 pay6_0277)))) pay6_0278) (Group.append (Group.cut (d := 1) pay6_0279 (Group.mk (Word.by_slots pay6_0280 (Word.by_parts 12 pay6_0281 pay6_0282)))) (Group.append (Group.cut (d := 1) pay6_0283 (Group.append pay6_0284 pay6_0285)) pay6_0286))))) (Group.append (Group.cut (d := 2) pay6_0287 (Group.append (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay6_0288 (Word.by_parts 5 pay6_0289 pay6_0290))) pay6_0291) pay6_0292) (Group.cut (d := 1) pay6_0293 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0294 (Word.by_parts 8 pay6_0295 pay6_0296))) pay6_0297) (Group.append pay6_0298 pay6_0299)) (Group.append (Group.append (Group.cut (d := 0) pay6_0300 pay6_0301) pay6_0302) (Group.append pay6_0303 pay6_0304))))) (Group.append (Group.cut (d := 1) pay6_0305 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay6_0306 (Word.by_parts 7 pay6_0307 pay6_0308))) pay6_0309) pay6_0310) (Group.append pay6_0311 (Group.cut (d := 0) pay6_0312 pay6_0313))) (Group.append (Group.cut (d := 0) pay6_0314 pay6_0315) (Group.append pay6_0316 (Group.append pay6_0317 pay6_0318))))) pay6_0319))) (Group.append (Group.append pay6_0320 (Group.cut (d := 2) pay6_0321 (Group.append pay6_0322 pay6_0323))) (Group.cut (d := 2) pay6_0324 (Group.append pay6_0325 pay6_0326)))))))) (Group.append (Group.append pay6_0327 (Group.cut (d := 3) pay6_0328 (Group.append (Group.append pay6_0329 pay6_0330) (Group.append pay6_0331 pay6_0332)))) (Group.append (Group.cut (d := 3) pay6_0333 (Group.append (Group.append (Group.append pay6_0334 pay6_0335) (Group.cut (d := 2) pay6_0336 (Group.append pay6_0337 pay6_0338))) (Group.cut (d := 2) pay6_0339 (Group.append (Group.append pay6_0340 pay6_0341) (Group.append pay6_0342 pay6_0343))))) (Group.append pay6_0344 pay6_0345))))))) (Group.append (Group.append pay6_0346 (Group.cut (d := 4) pay6_0347 (Group.append pay6_0348 pay6_0349))) (Group.append (Group.cut (d := 4) pay6_0350 (Group.append pay6_0351 (Group.append pay6_0352 pay6_0353))) pay6_0354))))) (Group.append (Group.cut (d := 5) pay6_0355 (Group.append (Group.append pay6_0356 pay6_0357) (Group.cut (d := 4) pay6_0358 (Group.append pay6_0359 pay6_0360)))) (Group.append (Group.cut (d := 5) pay6_0361 (Group.append (Group.append pay6_0362 (Group.cut (d := 4) pay6_0363 (Group.append pay6_0364 pay6_0365))) pay6_0366)) (Group.cut (d := 5) pay6_0367 (Group.append pay6_0368 pay6_0369)))))
    exact result

end Myers.Payment
