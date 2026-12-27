module
public import OneSixteenth.Slice3
public import OneSixteenth.Slice4
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at0 : Slice.pass 3 Slice.b3_0 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at192 : Slice.pass 3 Slice.b3_192 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at384 : Slice.pass 3 Slice.b3_384 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at576 : Slice.pass 3 Slice.b3_576 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at768 : Slice.pass 3 Slice.b3_768 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at960 : Slice.pass 3 Slice.b3_960 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at1152 : Slice.pass 3 Slice.b3_1152 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at1316 : Slice.pass 3 Slice.b3_1316 (bandLines (LN3c 3 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_1_at1480 : Slice.pass 3 Slice.b3_1480 (bandLines (LN3c 3 1)) = true := by decide +kernel

theorem lines3_3_1 : linesOK 3 (bandLines (LN3c 3 1)) = true :=
  Slice.combine3 _ lines3_3_1_at0 lines3_3_1_at192 lines3_3_1_at384 lines3_3_1_at576 lines3_3_1_at768 lines3_3_1_at960 lines3_3_1_at1152 lines3_3_1_at1316 lines3_3_1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at0 : Slice.pass 3 Slice.b3_0 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at192 : Slice.pass 3 Slice.b3_192 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at384 : Slice.pass 3 Slice.b3_384 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at576 : Slice.pass 3 Slice.b3_576 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at768 : Slice.pass 3 Slice.b3_768 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at960 : Slice.pass 3 Slice.b3_960 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at1152 : Slice.pass 3 Slice.b3_1152 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at1316 : Slice.pass 3 Slice.b3_1316 (bandLines (LN3c 3 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_2_at1480 : Slice.pass 3 Slice.b3_1480 (bandLines (LN3c 3 2)) = true := by decide +kernel

theorem lines3_3_2 : linesOK 3 (bandLines (LN3c 3 2)) = true :=
  Slice.combine3 _ lines3_3_2_at0 lines3_3_2_at192 lines3_3_2_at384 lines3_3_2_at576 lines3_3_2_at768 lines3_3_2_at960 lines3_3_2_at1152 lines3_3_2_at1316 lines3_3_2_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at0 : Slice.pass 3 Slice.b3_0 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at192 : Slice.pass 3 Slice.b3_192 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at384 : Slice.pass 3 Slice.b3_384 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at576 : Slice.pass 3 Slice.b3_576 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at768 : Slice.pass 3 Slice.b3_768 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at960 : Slice.pass 3 Slice.b3_960 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at1152 : Slice.pass 3 Slice.b3_1152 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at1316 : Slice.pass 3 Slice.b3_1316 (bandLines (LN3c 3 3)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_3_at1480 : Slice.pass 3 Slice.b3_1480 (bandLines (LN3c 3 3)) = true := by decide +kernel

theorem lines3_3_3 : linesOK 3 (bandLines (LN3c 3 3)) = true :=
  Slice.combine3 _ lines3_3_3_at0 lines3_3_3_at192 lines3_3_3_at384 lines3_3_3_at576 lines3_3_3_at768 lines3_3_3_at960 lines3_3_3_at1152 lines3_3_3_at1316 lines3_3_3_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at0 : Slice.pass 3 Slice.b3_0 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at192 : Slice.pass 3 Slice.b3_192 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at384 : Slice.pass 3 Slice.b3_384 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at576 : Slice.pass 3 Slice.b3_576 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at768 : Slice.pass 3 Slice.b3_768 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at960 : Slice.pass 3 Slice.b3_960 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at1152 : Slice.pass 3 Slice.b3_1152 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at1316 : Slice.pass 3 Slice.b3_1316 (bandLines (LN3c 3 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_3_4_at1480 : Slice.pass 3 Slice.b3_1480 (bandLines (LN3c 3 4)) = true := by decide +kernel

theorem lines3_3_4 : linesOK 3 (bandLines (LN3c 3 4)) = true :=
  Slice.combine3 _ lines3_3_4_at0 lines3_3_4_at192 lines3_3_4_at384 lines3_3_4_at576 lines3_3_4_at768 lines3_3_4_at960 lines3_3_4_at1152 lines3_3_4_at1316 lines3_3_4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at0 : Slice.pass 4 Slice.b4_0 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at192 : Slice.pass 4 Slice.b4_192 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at384 : Slice.pass 4 Slice.b4_384 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at576 : Slice.pass 4 Slice.b4_576 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at768 : Slice.pass 4 Slice.b4_768 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at960 : Slice.pass 4 Slice.b4_960 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at1152 : Slice.pass 4 Slice.b4_1152 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at1316 : Slice.pass 4 Slice.b4_1316 (bandLines (LN3c 4 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_0_at1480 : Slice.pass 4 Slice.b4_1480 (bandLines (LN3c 4 0)) = true := by decide +kernel

theorem lines3_4_0 : linesOK 4 (bandLines (LN3c 4 0)) = true :=
  Slice.combine4 _ lines3_4_0_at0 lines3_4_0_at192 lines3_4_0_at384 lines3_4_0_at576 lines3_4_0_at768 lines3_4_0_at960 lines3_4_0_at1152 lines3_4_0_at1316 lines3_4_0_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at0 : Slice.pass 4 Slice.b4_0 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at192 : Slice.pass 4 Slice.b4_192 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at384 : Slice.pass 4 Slice.b4_384 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at576 : Slice.pass 4 Slice.b4_576 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at768 : Slice.pass 4 Slice.b4_768 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at960 : Slice.pass 4 Slice.b4_960 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at1152 : Slice.pass 4 Slice.b4_1152 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at1316 : Slice.pass 4 Slice.b4_1316 (bandLines (LN3c 4 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_4_1_at1480 : Slice.pass 4 Slice.b4_1480 (bandLines (LN3c 4 1)) = true := by decide +kernel

theorem lines3_4_1 : linesOK 4 (bandLines (LN3c 4 1)) = true :=
  Slice.combine4 _ lines3_4_1_at0 lines3_4_1_at192 lines3_4_1_at384 lines3_4_1_at576 lines3_4_1_at768 lines3_4_1_at960 lines3_4_1_at1152 lines3_4_1_at1316 lines3_4_1_at1480

end TG
end FangHuang
