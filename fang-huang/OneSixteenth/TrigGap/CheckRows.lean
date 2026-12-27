module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Rows of `SignData2`. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_ok2 : ROWS2.all rowOK = true := by decide +kernel

end TG
end FangHuang
