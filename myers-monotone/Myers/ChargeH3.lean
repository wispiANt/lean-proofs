module

public import Myers.ChargeCheck

@[expose] public section

-- Generated certificate. All bounds are checked by the Lean kernel.
namespace Myers.Payment.Charge.H3
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def b2_1 : Box := ⟨3,2,1,1,⟨6,19,3,0⟩,⟨10,20,1,0⟩⟩
theorem p2_1_0 : Rect b2_1 0 154 :=
  rect_ok b2_1 0 154 [0,0,0x0,0x50a,0x50a,0x0,0,0,0,0,0,0x0,0x50a,0x50a,0x50a,0x50a,0x50a,0x0,0,0,0,0,0x0,0x50a,0x50a,0x50a,0x50a,0x0,0,0,0,0,0,0x0,0x50a,0x50a,0x50a,0x0,0,0,0,0,0,0,0x0,0x0,0x0,0x0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s2_1 : Safe 3 2 1 := complete b2_1 (by decide +kernel) p2_1_0
def b3_1 : Box := ⟨3,3,1,1,⟨7,7,3,1⟩,⟨10,20,1,0⟩⟩
theorem p3_1_0 : Rect b3_1 0 11 :=
  rect_ok b3_1 0 11 [0x509000000,0x509000000,0x509000000,0x509000000,0,0,0,0,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s3_1 : Safe 3 3 1 := complete b3_1 (by decide +kernel) p3_1_0
def b3_3 : Box := ⟨3,3,3,2,⟨3,11,3,0⟩,⟨3,11,3,0⟩⟩
theorem p3_3_0 : Rect b3_3 0 81 :=
  rect_ok b3_3 0 81 [0,0,0,0x486000000000000000000,0x486000486000489000000,0x506000000000000000000,0,0,0,0,0,0x406000000000000000000,0x486000486000489000000,0x486000000000000000000,0,0,0,0,0,0x308000000000000000000,0x408000488000409000000,0x488000000000000000000,0,0,0,0,0,0x309000000000000000000,0x309000489000309000000,0x409000000000000000000,0,0,0,0,0,0,0x309000489000309000000,0x309000000000000000000,0,0,0,0,0,0,0,0x30a000000000000000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s3_3 : Safe 3 3 3 := complete b3_3 (by decide +kernel) p3_3_0
def b4_2 : Box := ⟨3,4,2,1,⟨1,5,6,1⟩,⟨2,8,3,0⟩⟩
theorem p4_2_0 : Rect b4_2 0 35 :=
  rect_ok b4_2 0 35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x50600050a,0,0,0,0,0,0x48600050a,0x50600050a,0,0,0,0,0x48600050a,0x48600050a,0x50600050a,0,0,0,0x48800050a,0x48800050a,0x48800050a,0x50800050a]
    (by decide +kernel) (by decide +kernel)
theorem s4_2 : Safe 3 4 2 := complete b4_2 (by decide +kernel) p4_2_0
def b4_3 : Box := ⟨3,4,3,2,⟨2,4,3,1⟩,⟨2,9,3,0⟩⟩
theorem p4_3_0 : Rect b4_3 0 24 :=
  rect_ok b4_3 0 24 [0,0,0,0,0,0,0x506000506000509000000,0,0,0,0,0,0x486000486000489000000,0x48600048600048900050a,0x506000506000509000000,0,0,0,0,0,0x486000486000489000000,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s4_3 : Safe 3 4 3 := complete b4_3 (by decide +kernel) p4_3_0
def b5_3 : Box := ⟨3,5,3,3,⟨3,3,3,1⟩,⟨6,20,1,0⟩⟩
theorem p5_3_0 : Rect b5_3 0 15 :=
  rect_ok b5_3 0 15 [0x48600048600048600048600048900050a,0x48600048600048600048600048900050a,0,0,0,0,0,0,0,0,0,0,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s5_3 : Safe 3 5 3 := complete b5_3 (by decide +kernel) p5_3_0
def b6_5 : Box := ⟨3,6,5,4,⟨1,1,3,1⟩,⟨0,4,10,0⟩⟩
theorem p6_5_0 : Rect b6_5 0 5 :=
  rect_ok b6_5 0 5 [0,0,0,0x30300030300048300030400030500048500030500030500048600030600030600000000030800030900050a,0]
    (by decide +kernel) (by decide +kernel)
theorem s6_5 : Safe 3 6 5 := complete b6_5 (by decide +kernel) p6_5_0
def b7_5 : Box := ⟨3,7,5,5,⟨1,1,3,1⟩,⟨3,20,1,0⟩⟩
theorem p7_5_0 : Rect b7_5 0 18 :=
  rect_ok b7_5 0 18 [0x30300030300048300030400030500048500030500030500048600030600030600000000030800030900050a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    (by decide +kernel) (by decide +kernel)
theorem s7_5 : Safe 3 7 5 := complete b7_5 (by decide +kernel) p7_5_0

theorem valid : Certificate 3 :=
  certify 3 [(2, 1), (3, 1), (3, 3), (4, 2), (4, 3), (5, 3), (6, 5), (7, 5)] [0x0,0x0,0x4080,0x404080,0x30404080,0x2030608080,0x142030608080,0xc182840608080,0x70c182840608080,0x4080e182840608080,0x284880e182840608080]
    (by decide +kernel) ⟨s2_1,s3_1,s3_3,s4_2,s4_3,s5_3,s6_5,s7_5,True.intro⟩

end Myers.Payment.Charge.H3
