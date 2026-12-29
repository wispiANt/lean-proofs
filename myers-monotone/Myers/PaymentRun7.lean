module

public import Myers.PaymentHalf
public import Myers.PaymentRun7_000
public import Myers.PaymentRun7_001
public import Myers.PaymentRun7_002
public import Myers.PaymentRun7_003
public import Myers.PaymentRun7_004
public import Myers.PaymentRun7_005
public import Myers.PaymentRun7_006
public import Myers.PaymentRun7_007
public import Myers.PaymentRun7_008
public import Myers.PaymentRun7_009
public import Myers.PaymentRun7_010
public import Myers.PaymentRun7_011
public import Myers.PaymentRun7_012
public import Myers.PaymentRun7_013
public import Myers.PaymentRun7_014
public import Myers.PaymentRun7_015
public import Myers.PaymentRun7_016
public import Myers.PaymentRun7_017
public import Myers.PaymentRun7_018
public import Myers.PaymentRun7_019
public import Myers.PaymentRun7_020
public import Myers.PaymentRun7_021
public import Myers.PaymentRun7_022
public import Myers.PaymentRun7_023
public import Myers.PaymentRun7_024
public import Myers.PaymentRun7_025
public import Myers.PaymentRun7_026
public import Myers.PaymentRun7_027

@[expose] public section

-- Generated certificate.
namespace Myers.Payment
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem check_7 : Word.search 7 3 (Word.maxSize 7) 7 (terminal 7) = true := by
  apply Group.start
  · decide +kernel
  · apply Group.half (by decide)
    have result := (Group.append (Group.append (Group.append (Group.append pay7_0000 (Group.cut (d := 6) pay7_0001 (Group.append pay7_0002 pay7_0003))) pay7_0004) (Group.cut (d := 6) pay7_0005 (Group.append (Group.append (Group.append pay7_0006 (Group.cut (d := 5) pay7_0007 (Group.append pay7_0008 (Group.append pay7_0009 pay7_0010)))) (Group.cut (d := 5) pay7_0011 (Group.append (Group.append (Group.append pay7_0012 (Group.cut (d := 4) pay7_0013 (Group.append (Group.append pay7_0014 pay7_0015) (Group.append pay7_0016 pay7_0017)))) (Group.cut (d := 4) pay7_0018 (Group.append (Group.append (Group.append pay7_0019 (Group.cut (d := 3) pay7_0020 (Group.append (Group.append pay7_0021 pay7_0022) (Group.append pay7_0023 pay7_0024)))) (Group.cut (d := 3) pay7_0025 (Group.append (Group.append (Group.append (Group.append (Group.cut (d := 2) (Group.mk (Word.by_slots pay7_0026 (Word.by_parts 10 pay7_0027 pay7_0028))) Group.empty) pay7_0029) (Group.cut (d := 2) pay7_0030 (Group.append (Group.append pay7_0031 pay7_0032) (Group.append pay7_0033 (Group.append pay7_0034 pay7_0035))))) (Group.cut (d := 2) pay7_0036 (Group.append (Group.append (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay7_0037 (Word.by_parts 10 pay7_0038 pay7_0039))) Group.empty) pay7_0040) (Group.cut (d := 1) pay7_0041 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay7_0042 (Word.by_parts 9 pay7_0043 pay7_0044))) pay7_0045) (Group.cut (d := 0) (Group.mk (Word.by_slots pay7_0046 (Word.by_parts 16 pay7_0047 pay7_0048))) (Group.append pay7_0049 pay7_0050))) (Group.append (Group.append (Group.cut (d := 0) pay7_0051 pay7_0052) pay7_0053) (Group.append pay7_0054 (Group.cut (d := 0) pay7_0055 pay7_0056)))))) (Group.cut (d := 1) pay7_0057 (Group.append (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay7_0058 (Word.by_parts 9 pay7_0059 pay7_0060))) pay7_0061) (Group.cut (d := 0) pay7_0062 pay7_0063)) (Group.append (Group.cut (d := 0) pay7_0064 (Group.append pay7_0065 pay7_0066)) (Group.cut (d := 0) pay7_0067 (Group.append pay7_0068 pay7_0069)))) (Group.append (Group.append (Group.append pay7_0070 pay7_0071) (Group.append pay7_0072 pay7_0073)) (Group.append (Group.cut (d := 0) pay7_0074 pay7_0075) (Group.cut (d := 0) pay7_0076 pay7_0077)))))) (Group.append (Group.append pay7_0078 (Group.cut (d := 1) pay7_0079 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay7_0080 (Word.by_parts 3 pay7_0081 pay7_0082))) pay7_0083) pay7_0084) (Group.append pay7_0085 (Group.cut (d := 0) pay7_0086 pay7_0087))))) (Group.append (Group.cut (d := 1) pay7_0088 (Group.append (Group.append (Group.cut (d := 0) (Group.mk (Word.by_slots pay7_0089 (Word.by_parts 3 pay7_0090 pay7_0091))) pay7_0092) pay7_0093) (Group.append (Group.cut (d := 0) pay7_0094 pay7_0095) (Group.cut (d := 0) pay7_0096 pay7_0097)))) (Group.append (Group.append pay7_0098 pay7_0099) pay7_0100)))))) (Group.append (Group.append pay7_0101 (Group.cut (d := 2) pay7_0102 (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay7_0103 (Word.by_parts 9 pay7_0104 pay7_0105))) Group.empty) pay7_0106) (Group.append pay7_0107 pay7_0108)))) (Group.append (Group.cut (d := 2) pay7_0109 (Group.append (Group.append (Group.cut (d := 1) (Group.mk (Word.by_slots pay7_0110 (Word.by_parts 7 pay7_0111 pay7_0112))) Group.empty) pay7_0113) (Group.append pay7_0114 pay7_0115))) (Group.append (Group.append pay7_0116 pay7_0117) pay7_0118)))))) (Group.append (Group.append pay7_0119 (Group.cut (d := 3) pay7_0120 (Group.append (Group.append pay7_0121 pay7_0122) (Group.append pay7_0123 pay7_0124)))) (Group.append (Group.cut (d := 3) pay7_0125 (Group.append (Group.append (Group.cut (d := 2) (Group.mk (Word.by_slots pay7_0126 (Word.by_parts 9 pay7_0127 pay7_0128))) Group.empty) pay7_0129) (Group.append pay7_0130 pay7_0131))) (Group.append pay7_0132 pay7_0133)))))) (Group.append (Group.append pay7_0134 (Group.cut (d := 4) pay7_0135 (Group.append (Group.append pay7_0136 pay7_0137) pay7_0138))) (Group.append (Group.cut (d := 4) pay7_0139 (Group.append pay7_0140 pay7_0141)) pay7_0142))))) (Group.append (Group.append pay7_0143 (Group.cut (d := 5) pay7_0144 (Group.append pay7_0145 pay7_0146))) (Group.append (Group.cut (d := 5) pay7_0147 (Group.append pay7_0148 pay7_0149)) pay7_0150))))) (Group.append (Group.cut (d := 6) pay7_0151 (Group.append (Group.append pay7_0152 pay7_0153) (Group.cut (d := 5) pay7_0154 (Group.append pay7_0155 pay7_0156)))) (Group.append (Group.cut (d := 6) pay7_0157 (Group.append (Group.append pay7_0158 (Group.cut (d := 5) pay7_0159 pay7_0160)) pay7_0161)) (Group.cut (d := 6) pay7_0162 (Group.append pay7_0163 pay7_0164)))))
    exact result

end Myers.Payment
