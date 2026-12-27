module
public import OneSixteenth.Slice5
public import OneSixteenth.Slice6
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at0 : Slice.pass 5 Slice.b5_0 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at192 : Slice.pass 5 Slice.b5_192 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at384 : Slice.pass 5 Slice.b5_384 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at576 : Slice.pass 5 Slice.b5_576 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at768 : Slice.pass 5 Slice.b5_768 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at960 : Slice.pass 5 Slice.b5_960 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at1152 : Slice.pass 5 Slice.b5_1152 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at1316 : Slice.pass 5 Slice.b5_1316 (bandLines (LN3c 5 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_3_at1480 : Slice.pass 5 Slice.b5_1480 (bandLines (LN3c 5 3)) = true := by decide +kernel

theorem lines3_5_3 : linesOK 5 (bandLines (LN3c 5 3)) = true :=
  Slice.combine5 _ lines3_5_3_at0 lines3_5_3_at192 lines3_5_3_at384 lines3_5_3_at576 lines3_5_3_at768 lines3_5_3_at960 lines3_5_3_at1152 lines3_5_3_at1316 lines3_5_3_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at0 : Slice.pass 5 Slice.b5_0 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at192 : Slice.pass 5 Slice.b5_192 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at384 : Slice.pass 5 Slice.b5_384 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at576 : Slice.pass 5 Slice.b5_576 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at768 : Slice.pass 5 Slice.b5_768 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at960 : Slice.pass 5 Slice.b5_960 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at1152 : Slice.pass 5 Slice.b5_1152 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at1316 : Slice.pass 5 Slice.b5_1316 (bandLines (LN3c 5 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_4_at1480 : Slice.pass 5 Slice.b5_1480 (bandLines (LN3c 5 4)) = true := by decide +kernel

theorem lines3_5_4 : linesOK 5 (bandLines (LN3c 5 4)) = true :=
  Slice.combine5 _ lines3_5_4_at0 lines3_5_4_at192 lines3_5_4_at384 lines3_5_4_at576 lines3_5_4_at768 lines3_5_4_at960 lines3_5_4_at1152 lines3_5_4_at1316 lines3_5_4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_0_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 0)) = true := by decide +kernel

theorem lines3_6_0 : linesOK 6 (bandLines (LN3c 6 0)) = true :=
  Slice.combine6 _ lines3_6_0_at0 lines3_6_0_at192 lines3_6_0_at384 lines3_6_0_at576 lines3_6_0_at768 lines3_6_0_at960 lines3_6_0_at1152 lines3_6_0_at1316 lines3_6_0_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_1_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 1)) = true := by decide +kernel

theorem lines3_6_1 : linesOK 6 (bandLines (LN3c 6 1)) = true :=
  Slice.combine6 _ lines3_6_1_at0 lines3_6_1_at192 lines3_6_1_at384 lines3_6_1_at576 lines3_6_1_at768 lines3_6_1_at960 lines3_6_1_at1152 lines3_6_1_at1316 lines3_6_1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_2_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 2)) = true := by decide +kernel

theorem lines3_6_2 : linesOK 6 (bandLines (LN3c 6 2)) = true :=
  Slice.combine6 _ lines3_6_2_at0 lines3_6_2_at192 lines3_6_2_at384 lines3_6_2_at576 lines3_6_2_at768 lines3_6_2_at960 lines3_6_2_at1152 lines3_6_2_at1316 lines3_6_2_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_3_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 3)) = true := by decide +kernel

theorem lines3_6_3 : linesOK 6 (bandLines (LN3c 6 3)) = true :=
  Slice.combine6 _ lines3_6_3_at0 lines3_6_3_at192 lines3_6_3_at384 lines3_6_3_at576 lines3_6_3_at768 lines3_6_3_at960 lines3_6_3_at1152 lines3_6_3_at1316 lines3_6_3_at1480

end TG
end FangHuang
