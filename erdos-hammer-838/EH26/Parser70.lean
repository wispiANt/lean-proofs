module

public import EH26.Wire70

/-! One numeric index reads a complete list of answered-pass inputs.
Require a successful schedule build and the actual terminal test. -/

@[expose] public section
namespace EH26.Frame.Parser70
open Std Trajectory Cert50 Cert64 Wire70
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
variable {u : Family} (t : OptionTable u) (p : Packet)

def terminal := End66.tests (Script.compile t).machine t

end EH26.Frame.Parser70
