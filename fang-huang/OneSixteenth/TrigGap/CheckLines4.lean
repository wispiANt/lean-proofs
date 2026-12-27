module
public import OneSixteenth.Slice4
public import OneSixteenth.Slice5
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at0 : Slice.pass 4 Slice.b4_0 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at192 : Slice.pass 4 Slice.b4_192 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at384 : Slice.pass 4 Slice.b4_384 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at576 : Slice.pass 4 Slice.b4_576 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at768 : Slice.pass 4 Slice.b4_768 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at960 : Slice.pass 4 Slice.b4_960 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at1152 : Slice.pass 4 Slice.b4_1152 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at1316 : Slice.pass 4 Slice.b4_1316 (bandLines (LN3c 4 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_2_at1480 : Slice.pass 4 Slice.b4_1480 (bandLines (LN3c 4 2)) = true := by decide +kernel

theorem lines3_4_2 : linesOK 4 (bandLines (LN3c 4 2)) = true :=
  Slice.combine4 _ lines3_4_2_at0 lines3_4_2_at192 lines3_4_2_at384 lines3_4_2_at576 lines3_4_2_at768 lines3_4_2_at960 lines3_4_2_at1152 lines3_4_2_at1316 lines3_4_2_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at0 : Slice.pass 4 Slice.b4_0 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at192 : Slice.pass 4 Slice.b4_192 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at384 : Slice.pass 4 Slice.b4_384 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at576 : Slice.pass 4 Slice.b4_576 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at768 : Slice.pass 4 Slice.b4_768 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at960 : Slice.pass 4 Slice.b4_960 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at1152 : Slice.pass 4 Slice.b4_1152 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at1316 : Slice.pass 4 Slice.b4_1316 (bandLines (LN3c 4 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_3_at1480 : Slice.pass 4 Slice.b4_1480 (bandLines (LN3c 4 3)) = true := by decide +kernel

theorem lines3_4_3 : linesOK 4 (bandLines (LN3c 4 3)) = true :=
  Slice.combine4 _ lines3_4_3_at0 lines3_4_3_at192 lines3_4_3_at384 lines3_4_3_at576 lines3_4_3_at768 lines3_4_3_at960 lines3_4_3_at1152 lines3_4_3_at1316 lines3_4_3_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at0 : Slice.pass 4 Slice.b4_0 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at192 : Slice.pass 4 Slice.b4_192 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at384 : Slice.pass 4 Slice.b4_384 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at576 : Slice.pass 4 Slice.b4_576 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at768 : Slice.pass 4 Slice.b4_768 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at960 : Slice.pass 4 Slice.b4_960 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at1152 : Slice.pass 4 Slice.b4_1152 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at1316 : Slice.pass 4 Slice.b4_1316 (bandLines (LN3c 4 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_4_at1480 : Slice.pass 4 Slice.b4_1480 (bandLines (LN3c 4 4)) = true := by decide +kernel

theorem lines3_4_4 : linesOK 4 (bandLines (LN3c 4 4)) = true :=
  Slice.combine4 _ lines3_4_4_at0 lines3_4_4_at192 lines3_4_4_at384 lines3_4_4_at576 lines3_4_4_at768 lines3_4_4_at960 lines3_4_4_at1152 lines3_4_4_at1316 lines3_4_4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at0 : Slice.pass 5 Slice.b5_0 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at192 : Slice.pass 5 Slice.b5_192 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at384 : Slice.pass 5 Slice.b5_384 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at576 : Slice.pass 5 Slice.b5_576 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at768 : Slice.pass 5 Slice.b5_768 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at960 : Slice.pass 5 Slice.b5_960 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at1152 : Slice.pass 5 Slice.b5_1152 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at1316 : Slice.pass 5 Slice.b5_1316 (bandLines (LN3c 5 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_0_at1480 : Slice.pass 5 Slice.b5_1480 (bandLines (LN3c 5 0)) = true := by decide +kernel

theorem lines3_5_0 : linesOK 5 (bandLines (LN3c 5 0)) = true :=
  Slice.combine5 _ lines3_5_0_at0 lines3_5_0_at192 lines3_5_0_at384 lines3_5_0_at576 lines3_5_0_at768 lines3_5_0_at960 lines3_5_0_at1152 lines3_5_0_at1316 lines3_5_0_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at0 : Slice.pass 5 Slice.b5_0 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at192 : Slice.pass 5 Slice.b5_192 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at384 : Slice.pass 5 Slice.b5_384 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at576 : Slice.pass 5 Slice.b5_576 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at768 : Slice.pass 5 Slice.b5_768 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at960 : Slice.pass 5 Slice.b5_960 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at1152 : Slice.pass 5 Slice.b5_1152 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at1316 : Slice.pass 5 Slice.b5_1316 (bandLines (LN3c 5 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_1_at1480 : Slice.pass 5 Slice.b5_1480 (bandLines (LN3c 5 1)) = true := by decide +kernel

theorem lines3_5_1 : linesOK 5 (bandLines (LN3c 5 1)) = true :=
  Slice.combine5 _ lines3_5_1_at0 lines3_5_1_at192 lines3_5_1_at384 lines3_5_1_at576 lines3_5_1_at768 lines3_5_1_at960 lines3_5_1_at1152 lines3_5_1_at1316 lines3_5_1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at0 : Slice.pass 5 Slice.b5_0 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at192 : Slice.pass 5 Slice.b5_192 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at384 : Slice.pass 5 Slice.b5_384 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at576 : Slice.pass 5 Slice.b5_576 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at768 : Slice.pass 5 Slice.b5_768 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at960 : Slice.pass 5 Slice.b5_960 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at1152 : Slice.pass 5 Slice.b5_1152 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at1316 : Slice.pass 5 Slice.b5_1316 (bandLines (LN3c 5 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_5_2_at1480 : Slice.pass 5 Slice.b5_1480 (bandLines (LN3c 5 2)) = true := by decide +kernel

theorem lines3_5_2 : linesOK 5 (bandLines (LN3c 5 2)) = true :=
  Slice.combine5 _ lines3_5_2_at0 lines3_5_2_at192 lines3_5_2_at384 lines3_5_2_at576 lines3_5_2_at768 lines3_5_2_at960 lines3_5_2_at1152 lines3_5_2_at1316 lines3_5_2_at1480

end TG
end FangHuang
