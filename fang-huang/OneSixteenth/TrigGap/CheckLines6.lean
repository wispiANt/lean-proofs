module
public import OneSixteenth.Slice6
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Band lines of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 4)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_4_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 4)) = true := by decide +kernel

theorem lines3_6_4 : linesOK 6 (bandLines (LN3c 6 4)) = true :=
  Slice.combine6 _ lines3_6_4_at0 lines3_6_4_at192 lines3_6_4_at384 lines3_6_4_at576 lines3_6_4_at768 lines3_6_4_at960 lines3_6_4_at1152 lines3_6_4_at1316 lines3_6_4_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 5)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_5_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 5)) = true := by decide +kernel

theorem lines3_6_5 : linesOK 6 (bandLines (LN3c 6 5)) = true :=
  Slice.combine6 _ lines3_6_5_at0 lines3_6_5_at192 lines3_6_5_at384 lines3_6_5_at576 lines3_6_5_at768 lines3_6_5_at960 lines3_6_5_at1152 lines3_6_5_at1316 lines3_6_5_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 6)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_6_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 6)) = true := by decide +kernel

theorem lines3_6_6 : linesOK 6 (bandLines (LN3c 6 6)) = true :=
  Slice.combine6 _ lines3_6_6_at0 lines3_6_6_at192 lines3_6_6_at384 lines3_6_6_at576 lines3_6_6_at768 lines3_6_6_at960 lines3_6_6_at1152 lines3_6_6_at1316 lines3_6_6_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 7)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_7_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 7)) = true := by decide +kernel

theorem lines3_6_7 : linesOK 6 (bandLines (LN3c 6 7)) = true :=
  Slice.combine6 _ lines3_6_7_at0 lines3_6_7_at192 lines3_6_7_at384 lines3_6_7_at576 lines3_6_7_at768 lines3_6_7_at960 lines3_6_7_at1152 lines3_6_7_at1316 lines3_6_7_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 8)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_8_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 8)) = true := by decide +kernel

theorem lines3_6_8 : linesOK 6 (bandLines (LN3c 6 8)) = true :=
  Slice.combine6 _ lines3_6_8_at0 lines3_6_8_at192 lines3_6_8_at384 lines3_6_8_at576 lines3_6_8_at768 lines3_6_8_at960 lines3_6_8_at1152 lines3_6_8_at1316 lines3_6_8_at1480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at0 : Slice.pass 6 Slice.b6_0 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at192 : Slice.pass 6 Slice.b6_192 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at384 : Slice.pass 6 Slice.b6_384 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at576 : Slice.pass 6 Slice.b6_576 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at768 : Slice.pass 6 Slice.b6_768 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at960 : Slice.pass 6 Slice.b6_960 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at1152 : Slice.pass 6 Slice.b6_1152 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at1316 : Slice.pass 6 Slice.b6_1316 (bandLines (LN3c 6 9)) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lines3_6_9_at1480 : Slice.pass 6 Slice.b6_1480 (bandLines (LN3c 6 9)) = true := by decide +kernel

theorem lines3_6_9 : linesOK 6 (bandLines (LN3c 6 9)) = true :=
  Slice.combine6 _ lines3_6_9_at0 lines3_6_9_at192 lines3_6_9_at384 lines3_6_9_at576 lines3_6_9_at768 lines3_6_9_at960 lines3_6_9_at1152 lines3_6_9_at1316 lines3_6_9_at1480

end TG
end FangHuang
