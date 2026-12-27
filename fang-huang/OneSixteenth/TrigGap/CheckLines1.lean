module
public import OneSixteenth.Slice1
public import OneSixteenth.Slice2
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at0 : Slice.pass 1 Slice.b1_0 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at192 : Slice.pass 1 Slice.b1_192 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at384 : Slice.pass 1 Slice.b1_384 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at576 : Slice.pass 1 Slice.b1_576 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at768 : Slice.pass 1 Slice.b1_768 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at960 : Slice.pass 1 Slice.b1_960 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at1152 : Slice.pass 1 Slice.b1_1152 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at1316 : Slice.pass 1 Slice.b1_1316 (bandLines (LN3c 1 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_0_at1480 : Slice.pass 1 Slice.b1_1480 (bandLines (LN3c 1 0)) = true := by decide +kernel

theorem lines3_1_0 : linesOK 1 (bandLines (LN3c 1 0)) = true :=
  Slice.combine1 _ lines3_1_0_at0 lines3_1_0_at192 lines3_1_0_at384 lines3_1_0_at576 lines3_1_0_at768 lines3_1_0_at960 lines3_1_0_at1152 lines3_1_0_at1316 lines3_1_0_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at0 : Slice.pass 1 Slice.b1_0 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at192 : Slice.pass 1 Slice.b1_192 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at384 : Slice.pass 1 Slice.b1_384 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at576 : Slice.pass 1 Slice.b1_576 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at768 : Slice.pass 1 Slice.b1_768 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at960 : Slice.pass 1 Slice.b1_960 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at1152 : Slice.pass 1 Slice.b1_1152 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at1316 : Slice.pass 1 Slice.b1_1316 (bandLines (LN3c 1 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_1_at1480 : Slice.pass 1 Slice.b1_1480 (bandLines (LN3c 1 1)) = true := by decide +kernel

theorem lines3_1_1 : linesOK 1 (bandLines (LN3c 1 1)) = true :=
  Slice.combine1 _ lines3_1_1_at0 lines3_1_1_at192 lines3_1_1_at384 lines3_1_1_at576 lines3_1_1_at768 lines3_1_1_at960 lines3_1_1_at1152 lines3_1_1_at1316 lines3_1_1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at0 : Slice.pass 1 Slice.b1_0 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at192 : Slice.pass 1 Slice.b1_192 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at384 : Slice.pass 1 Slice.b1_384 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at576 : Slice.pass 1 Slice.b1_576 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at768 : Slice.pass 1 Slice.b1_768 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at960 : Slice.pass 1 Slice.b1_960 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at1152 : Slice.pass 1 Slice.b1_1152 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at1316 : Slice.pass 1 Slice.b1_1316 (bandLines (LN3c 1 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_1_2_at1480 : Slice.pass 1 Slice.b1_1480 (bandLines (LN3c 1 2)) = true := by decide +kernel

theorem lines3_1_2 : linesOK 1 (bandLines (LN3c 1 2)) = true :=
  Slice.combine1 _ lines3_1_2_at0 lines3_1_2_at192 lines3_1_2_at384 lines3_1_2_at576 lines3_1_2_at768 lines3_1_2_at960 lines3_1_2_at1152 lines3_1_2_at1316 lines3_1_2_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 0)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_0_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 0)) = true := by decide +kernel

theorem lines3_2_0 : linesOK 2 (bandLines (LN3c 2 0)) = true :=
  Slice.combine2 _ lines3_2_0_at0 lines3_2_0_at192 lines3_2_0_at384 lines3_2_0_at576 lines3_2_0_at768 lines3_2_0_at960 lines3_2_0_at1152 lines3_2_0_at1316 lines3_2_0_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_1_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 1)) = true := by decide +kernel

theorem lines3_2_1 : linesOK 2 (bandLines (LN3c 2 1)) = true :=
  Slice.combine2 _ lines3_2_1_at0 lines3_2_1_at192 lines3_2_1_at384 lines3_2_1_at576 lines3_2_1_at768 lines3_2_1_at960 lines3_2_1_at1152 lines3_2_1_at1316 lines3_2_1_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at0 : Slice.pass 2 Slice.b2_0 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at192 : Slice.pass 2 Slice.b2_192 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at384 : Slice.pass 2 Slice.b2_384 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at576 : Slice.pass 2 Slice.b2_576 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at768 : Slice.pass 2 Slice.b2_768 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at960 : Slice.pass 2 Slice.b2_960 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at1152 : Slice.pass 2 Slice.b2_1152 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at1316 : Slice.pass 2 Slice.b2_1316 (bandLines (LN3c 2 2)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_2_2_at1480 : Slice.pass 2 Slice.b2_1480 (bandLines (LN3c 2 2)) = true := by decide +kernel

theorem lines3_2_2 : linesOK 2 (bandLines (LN3c 2 2)) = true :=
  Slice.combine2 _ lines3_2_2_at0 lines3_2_2_at192 lines3_2_2_at384 lines3_2_2_at576 lines3_2_2_at768 lines3_2_2_at960 lines3_2_2_at1152 lines3_2_2_at1316 lines3_2_2_at1480

end TG
end FangHuang
