module

public import Myers.PaymentHalf
public import Myers.PaymentRun4_000
public import Myers.PaymentRun4_001
public import Myers.PaymentRun4_002
public import Myers.PaymentRun4_003
public import Myers.PaymentRun4_004
public import Myers.PaymentRun4_005
public import Myers.PaymentRun4_006
public import Myers.PaymentRun4_007
public import Myers.PaymentRun4_008
public import Myers.PaymentRun4_009
public import Myers.PaymentRun4_010
public import Myers.PaymentRun4_011
public import Myers.PaymentRun4_012
public import Myers.PaymentRun4_013
public import Myers.PaymentRun4_014
public import Myers.PaymentRun4_015
public import Myers.PaymentRun4_016
public import Myers.PaymentRun4_017
public import Myers.PaymentRun4_018
public import Myers.PaymentRun4_019
public import Myers.PaymentRun4_020
public import Myers.PaymentRun4_021
public import Myers.PaymentRun4_022
public import Myers.PaymentRun4_023
public import Myers.PaymentRun4_024
public import Myers.PaymentRun4_025
public import Myers.PaymentRun4_026
public import Myers.PaymentRun4_027
public import Myers.PaymentRun4_028
public import Myers.PaymentRun4_029
public import Myers.PaymentRun4_030
public import Myers.PaymentRun4_031
public import Myers.PaymentRun4_032
public import Myers.PaymentRun4_033
public import Myers.PaymentRun4_034
public import Myers.PaymentRun4_035
public import Myers.PaymentRun4_036
public import Myers.PaymentRun4_037
public import Myers.PaymentRun4_038
public import Myers.PaymentRun4_039
public import Myers.PaymentRun4_040
public import Myers.PaymentRun4_041
public import Myers.PaymentRun4_042
public import Myers.PaymentRun4_043
public import Myers.PaymentRun4_044
public import Myers.PaymentRun4_045
public import Myers.PaymentRun4_046
public import Myers.PaymentRun4_047
public import Myers.PaymentRun4_048
public import Myers.PaymentRun4_049
public import Myers.PaymentRun4_050
public import Myers.PaymentRun4_051
public import Myers.PaymentRun4_052
public import Myers.PaymentRun4_053
public import Myers.PaymentRun4_054
public import Myers.PaymentRun4_055
public import Myers.PaymentRun4_056
public import Myers.PaymentRun4_057
public import Myers.PaymentRun4_058
public import Myers.PaymentRun4_059
public import Myers.PaymentRun4_060
public import Myers.PaymentRun4_061
public import Myers.PaymentRun4_062
public import Myers.PaymentRun4_063
public import Myers.PaymentRun4_064
public import Myers.PaymentRun4_065
public import Myers.PaymentRun4_066
public import Myers.PaymentRun4_067

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem check_4 : Word.search 4 8 (Word.maxSize 4) 4 (terminal 4) = true := by
  apply Group.start
  · decide +kernel
  · apply Group.half (by decide)
    have result := (Group.append (Group.append (Group.append (Group.append pay4_0000 (Group.cut (d := 3) pay4_0001 (Group.append (Group.cut (d := 2) pay4_0002 (Group.append pay4_0003 pay4_0004)) (Group.append pay4_0005 (Group.append (Group.cut (d := 2) pay4_0006 pay4_0007) pay4_0008))))) pay4_0009) (Group.cut (d := 3) pay4_0010 (Group.append (Group.append (Group.append (Group.append pay4_0011 pay4_0012) (Group.cut (d := 2) pay4_0013 (Group.append (Group.append (Group.cut (d := 1) pay4_0014 (Group.mk (Word.by_slots pay4_0015 (Word.by_parts 8 pay4_0016 pay4_0017)))) (Group.cut (d := 1) pay4_0018 (Group.append (Group.append (Group.append (Group.append pay4_0019 (Group.cut (d := 0) pay4_0020 (Group.append pay4_0021 pay4_0022))) (Group.append pay4_0023 pay4_0024)) (Group.append (Group.append pay4_0025 (Group.append (Group.cut (d := 0) pay4_0026 pay4_0027) pay4_0028)) (Group.append pay4_0029 pay4_0030))) (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0031 (Word.by_parts 4 pay4_0032 pay4_0033))) pay4_0034) (Group.mk (Word.by_slots pay4_0035 (Word.by_parts 3 pay4_0036 (Word.by_parts 8 pay4_0037 pay4_0038))))) (Group.append (Group.append pay4_0039 pay4_0040) (Group.append pay4_0041 pay4_0042)))))) (Group.append (Group.append pay4_0043 (Group.cut (d := 1) pay4_0044 (Group.append (Group.append (Group.append pay4_0045 pay4_0046) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0047 (Word.by_parts 2 pay4_0048 (Word.by_parts 7 pay4_0049 pay4_0050)))) pay4_0051)) (Group.append (Group.mk (Word.by_slots pay4_0052 (Word.by_parts 2 pay4_0053 (Word.by_parts 7 pay4_0054 pay4_0055)))) (Group.append (Group.append pay4_0056 pay4_0057) (Group.append pay4_0058 pay4_0059)))))) (Group.append (Group.append pay4_0060 (Group.cut (d := 1) pay4_0061 (Group.mk (Word.by_slots pay4_0062 (Word.by_parts 9 pay4_0063 pay4_0064))))) (Group.append (Group.cut (d := 1) pay4_0065 (Group.append pay4_0066 pay4_0067)) pay4_0068)))))) (Group.cut (d := 2) pay4_0069 (Group.append (Group.append (Group.append (Group.append (Group.cut (d := 1) pay4_0070 (Group.append pay4_0071 pay4_0072)) (Group.append (Group.cut (d := 1) pay4_0073 (Group.append (Group.append (Group.cut (d := 0) pay4_0074 pay4_0075) (Group.append pay4_0076 (Group.append pay4_0077 pay4_0078))) (Group.append (Group.cut (d := 0) pay4_0079 pay4_0080) (Group.append pay4_0081 pay4_0082)))) pay4_0083)) (Group.cut (d := 1) pay4_0084 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0085 (Word.by_parts 5 pay4_0086 pay4_0087))) (Group.append (Group.append pay4_0088 pay4_0089) (Group.append pay4_0090 pay4_0091))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0092 (Word.by_parts 11 pay4_0093 pay4_0094))) (Group.append (Group.append pay4_0095 pay4_0096) (Group.append pay4_0097 pay4_0098))) (Group.append (Group.append (Group.append pay4_0099 (Group.cut (d := 0) pay4_0100 pay4_0101)) pay4_0102) (Group.cut (d := 0) pay4_0103 (Group.append pay4_0104 (Group.append pay4_0105 pay4_0106)))))) (Group.append (Group.append (Group.append (Group.append pay4_0107 (Group.append pay4_0108 pay4_0109)) (Group.cut (d := 0) pay4_0110 (Group.append pay4_0111 pay4_0112))) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0113 (Word.by_parts 13 pay4_0114 pay4_0115))) (Group.append pay4_0116 pay4_0117))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0118 (Word.by_parts 13 pay4_0119 pay4_0120))) (Group.append (Group.append pay4_0121 pay4_0122) (Group.append pay4_0123 pay4_0124))) pay4_0125))))) (Group.cut (d := 1) pay4_0126 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0127 (Word.by_parts 7 pay4_0128 pay4_0129))) (Group.append (Group.append pay4_0130 pay4_0131) (Group.append pay4_0132 pay4_0133))) (Group.append (Group.cut (d := 0) pay4_0134 (Group.append (Group.append pay4_0135 pay4_0136) (Group.append pay4_0137 pay4_0138))) pay4_0139)) (Group.append (Group.append (Group.cut (d := 0) pay4_0140 (Group.append pay4_0141 pay4_0142)) (Group.cut (d := 0) pay4_0143 (Group.append pay4_0144 pay4_0145))) (Group.append (Group.cut (d := 0) pay4_0146 (Group.append pay4_0147 pay4_0148)) (Group.append pay4_0149 (Group.cut (d := 0) pay4_0150 (Group.append pay4_0151 pay4_0152)))))) (Group.append (Group.append (Group.append (Group.append pay4_0153 pay4_0154) (Group.append pay4_0155 (Group.append pay4_0156 pay4_0157))) (Group.append (Group.cut (d := 0) pay4_0158 pay4_0159) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0160 (Word.by_parts 13 pay4_0161 pay4_0162))) (Group.append pay4_0163 pay4_0164)))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0165 (Word.by_parts 12 pay4_0166 pay4_0167))) (Group.append (Group.append pay4_0168 pay4_0169) (Group.append pay4_0170 pay4_0171))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0172 (Word.by_parts 12 pay4_0173 pay4_0174))) (Group.append (Group.append pay4_0175 pay4_0176) (Group.append pay4_0177 pay4_0178))) pay4_0179)))))) (Group.append (Group.append (Group.append (Group.cut (d := 1) pay4_0180 (Group.append (Group.append (Group.append pay4_0181 pay4_0182) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0183 (Word.by_parts 13 pay4_0184 pay4_0185))) pay4_0186)) (Group.append pay4_0187 pay4_0188))) (Group.cut (d := 1) pay4_0189 pay4_0190)) (Group.cut (d := 1) pay4_0191 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0192 (Word.by_parts 2 pay4_0193 (Word.by_parts 8 pay4_0194 pay4_0195)))) (Group.append (Group.append pay4_0196 pay4_0197) (Group.append pay4_0198 pay4_0199))) (Group.append pay4_0200 (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0201 (Word.by_parts 13 pay4_0202 pay4_0203))) (Group.append pay4_0204 pay4_0205)))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0206 (Word.by_parts 13 pay4_0207 pay4_0208))) (Group.append pay4_0209 (Group.append pay4_0210 pay4_0211))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0212 (Word.by_parts 12 pay4_0213 pay4_0214))) (Group.append (Group.append pay4_0215 pay4_0216) (Group.append pay4_0217 pay4_0218))) (Group.cut (d := 0) pay4_0219 pay4_0220)))))) (Group.append (Group.cut (d := 1) pay4_0221 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0222 (Word.by_parts 3 pay4_0223 pay4_0224))) (Group.append (Group.append pay4_0225 pay4_0226) (Group.append pay4_0227 pay4_0228))) (Group.append (Group.cut (d := 0) pay4_0229 pay4_0230) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0231 (Word.by_parts 12 pay4_0232 pay4_0233))) (Group.append pay4_0234 pay4_0235)))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0236 (Word.by_parts 10 pay4_0237 pay4_0238))) (Group.append (Group.append pay4_0239 pay4_0240) (Group.append pay4_0241 pay4_0242))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0243 (Word.by_parts 10 pay4_0244 pay4_0245))) (Group.append (Group.append pay4_0246 pay4_0247) (Group.append pay4_0248 pay4_0249))) pay4_0250)))) (Group.append (Group.append (Group.append pay4_0251 (Group.cut (d := 1) pay4_0252 (Group.append pay4_0253 pay4_0254))) (Group.cut (d := 1) pay4_0255 (Group.append (Group.append (Group.mk (Word.by_slots pay4_0256 (Word.by_parts 7 pay4_0257 pay4_0258))) pay4_0259) (Group.append pay4_0260 (Group.append pay4_0261 pay4_0262))))) (Group.append (Group.cut (d := 1) pay4_0263 (Group.append (Group.append (Group.mk (Word.by_slots pay4_0264 (Word.by_parts 8 pay4_0265 pay4_0266))) (Group.append pay4_0267 pay4_0268)) (Group.append (Group.cut (d := 0) pay4_0269 pay4_0270) (Group.append (Group.cut (d := 0) pay4_0271 pay4_0272) pay4_0273)))) pay4_0274))))))) (Group.append (Group.append pay4_0275 (Group.cut (d := 2) pay4_0276 (Group.append (Group.append (Group.cut (d := 1) pay4_0277 (Group.mk (Word.by_slots pay4_0278 (Word.by_parts 6 pay4_0279 pay4_0280)))) pay4_0281) (Group.append (Group.cut (d := 1) pay4_0282 (Group.mk (Word.by_slots pay4_0283 (Word.by_parts 9 pay4_0284 pay4_0285)))) (Group.append (Group.cut (d := 1) pay4_0286 (Group.append pay4_0287 pay4_0288)) pay4_0289))))) (Group.append (Group.cut (d := 2) pay4_0290 (Group.append (Group.append (Group.append (Group.cut (d := 1) pay4_0291 (Group.append pay4_0292 pay4_0293)) (Group.append pay4_0294 (Group.cut (d := 1) pay4_0295 (Group.append pay4_0296 pay4_0297)))) (Group.cut (d := 1) pay4_0298 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0299 (Word.by_parts 4 pay4_0300 pay4_0301))) pay4_0302) pay4_0303) (Group.append pay4_0304 (Group.cut (d := 0) pay4_0305 pay4_0306))) (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0307 (Word.by_parts 14 pay4_0308 pay4_0309))) pay4_0310) pay4_0311) (Group.append pay4_0312 pay4_0313))))) (Group.append (Group.cut (d := 1) pay4_0314 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0315 (Word.by_parts 6 pay4_0316 pay4_0317))) pay4_0318) pay4_0319) (Group.append (Group.cut (d := 0) pay4_0320 pay4_0321) (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0322 (Word.by_parts 13 pay4_0323 pay4_0324))) pay4_0325))) (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay4_0326 (Word.by_parts 13 pay4_0327 pay4_0328))) pay4_0329) (Group.append pay4_0330 pay4_0331)))) pay4_0332))) (Group.append (Group.append pay4_0333 (Group.cut (d := 2) pay4_0334 pay4_0335)) (Group.cut (d := 2) pay4_0336 pay4_0337))))))) (Group.append (Group.cut (d := 3) pay4_0338 (Group.append (Group.append (Group.append (Group.append pay4_0339 (Group.cut (d := 2) pay4_0340 pay4_0341)) (Group.cut (d := 2) pay4_0342 pay4_0343)) (Group.append (Group.cut (d := 2) pay4_0344 (Group.append pay4_0345 pay4_0346)) pay4_0347)) (Group.cut (d := 2) pay4_0348 (Group.append (Group.append pay4_0349 (Group.cut (d := 1) pay4_0350 (Group.append (Group.append (Group.append pay4_0351 pay4_0352) (Group.append pay4_0353 (Group.cut (d := 0) pay4_0354 pay4_0355))) (Group.append (Group.append (Group.append pay4_0356 pay4_0357) pay4_0358) (Group.append pay4_0359 pay4_0360))))) (Group.append (Group.cut (d := 1) pay4_0361 (Group.append (Group.append (Group.append (Group.append pay4_0362 pay4_0363) (Group.cut (d := 0) pay4_0364 pay4_0365)) (Group.cut (d := 0) pay4_0366 pay4_0367)) (Group.append (Group.append pay4_0368 pay4_0369) (Group.append pay4_0370 pay4_0371)))) (Group.append (Group.append pay4_0372 (Group.cut (d := 1) pay4_0373 (Group.append (Group.append pay4_0374 pay4_0375) pay4_0376))) pay4_0377)))))) (Group.append (Group.cut (d := 3) pay4_0378 (Group.append (Group.append pay4_0379 (Group.cut (d := 2) pay4_0380 (Group.append pay4_0381 pay4_0382))) (Group.append (Group.cut (d := 2) pay4_0383 (Group.append (Group.append pay4_0384 (Group.cut (d := 1) pay4_0385 (Group.append pay4_0386 pay4_0387))) (Group.append pay4_0388 (Group.append (Group.cut (d := 1) pay4_0389 (Group.append pay4_0390 pay4_0391)) pay4_0392)))) (Group.append pay4_0393 pay4_0394)))) (Group.cut (d := 3) pay4_0395 (Group.append (Group.append pay4_0396 (Group.cut (d := 2) pay4_0397 (Group.append pay4_0398 (Group.append pay4_0399 pay4_0400)))) (Group.cut (d := 2) pay4_0401 (Group.append pay4_0402 (Group.append pay4_0403 pay4_0404))))))))
    exact result

end Myers.Payment
