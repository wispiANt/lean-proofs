module
public import OneSixteenth.Slice2
public import OneSixteenth.Slice3
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_3_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 3)) = true := by decide +kernel

theorem lines3_2_3 : linesOK 2 (bandLines (LN3c 2 3)) = true :=
  Slice.combine2 _ lines3_2_3_at0 lines3_2_3_at192 lines3_2_3_at384 lines3_2_3_at576 lines3_2_3_at768 lines3_2_3_at960 lines3_2_3_at1152 lines3_2_3_at1316 lines3_2_3_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_4_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 4)) = true := by decide +kernel

theorem lines3_2_4 : linesOK 2 (bandLines (LN3c 2 4)) = true :=
  Slice.combine2 _ lines3_2_4_at0 lines3_2_4_at192 lines3_2_4_at384 lines3_2_4_at576 lines3_2_4_at768 lines3_2_4_at960 lines3_2_4_at1152 lines3_2_4_at1316 lines3_2_4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_5_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 5)) = true := by decide +kernel

theorem lines3_2_5 : linesOK 2 (bandLines (LN3c 2 5)) = true :=
  Slice.combine2 _ lines3_2_5_at0 lines3_2_5_at192 lines3_2_5_at384 lines3_2_5_at576 lines3_2_5_at768 lines3_2_5_at960 lines3_2_5_at1152 lines3_2_5_at1316 lines3_2_5_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_6_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 6)) = true := by decide +kernel

theorem lines3_2_6 : linesOK 2 (bandLines (LN3c 2 6)) = true :=
  Slice.combine2 _ lines3_2_6_at0 lines3_2_6_at192 lines3_2_6_at384 lines3_2_6_at576 lines3_2_6_at768 lines3_2_6_at960 lines3_2_6_at1152 lines3_2_6_at1316 lines3_2_6_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_7_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 7)) = true := by decide +kernel

theorem lines3_2_7 : linesOK 2 (bandLines (LN3c 2 7)) = true :=
  Slice.combine2 _ lines3_2_7_at0 lines3_2_7_at192 lines3_2_7_at384 lines3_2_7_at576 lines3_2_7_at768 lines3_2_7_at960 lines3_2_7_at1152 lines3_2_7_at1316 lines3_2_7_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at0 : Slice.pass 3 Slice.b3_0 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at192 : Slice.pass 3 Slice.b3_192 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at384 : Slice.pass 3 Slice.b3_384 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at576 : Slice.pass 3 Slice.b3_576 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at768 : Slice.pass 3 Slice.b3_768 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at960 : Slice.pass 3 Slice.b3_960 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at1152 : Slice.pass 3 Slice.b3_1152 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at1316 : Slice.pass 3 Slice.b3_1316 (bandLines (LN3c 3 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_0_at1480 : Slice.pass 3 Slice.b3_1480 (bandLines (LN3c 3 0)) = true := by decide +kernel

theorem lines3_3_0 : linesOK 3 (bandLines (LN3c 3 0)) = true :=
  Slice.combine3 _ lines3_3_0_at0 lines3_3_0_at192 lines3_3_0_at384 lines3_3_0_at576 lines3_3_0_at768 lines3_3_0_at960 lines3_3_0_at1152 lines3_3_0_at1316 lines3_3_0_at1480

end TG
end FangHuang
