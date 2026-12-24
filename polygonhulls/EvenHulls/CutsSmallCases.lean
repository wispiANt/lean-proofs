module
public import EvenHulls.CutsSmallCombine
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real
set_option maxHeartbeats 4000000 in
lemma c5_3 : Certificate 5 3 :=
  certify (by decide) valid5 (three b5_11 (by decide))
    ![0,1,1,1,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c5_4 : Certificate 5 4 :=
  certify (by decide) valid5 (four b5_11 (by decide) b5_12 b5_21)
    ![0,1,1,1,1] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c6_3 : Certificate 6 3 :=
  certify (by decide) valid6 (three b6_11 (by decide))
    ![0,1,0,1,1,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c6_4 : Certificate 6 4 :=
  certify (by decide) valid6 (four b6_11 (by decide) b6_12 b6_21)
    ![0,1,1,1,1,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c7_3 : Certificate 7 3 :=
  certify (by decide) valid7 (three b7_11 (by decide))
    ![0,1,0,1,0,1,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c8_3 : Certificate 8 3 :=
  certify (by decide) valid8 (three b8_11 (by decide))
    ![0,1,0,1,0,1,0,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c10_3 : Certificate 10 3 :=
  certify (by decide) valid10 (three b10_11 (by decide))
    ![0,0,1,0,0,1,0,1,0,0] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma c12_3 : Certificate 12 3 :=
  certify (by decide) valid12 (three b12_11 (by decide))
    ![0,0,0,1,0,0,1,0,0,1,0,0] (by decide +kernel) (by decide +kernel)

end EvenHulls.Small
