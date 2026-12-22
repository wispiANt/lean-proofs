module

public import EH26.Distinct74
public import EH26.Records75
public import EH26.Tag75

/-! The assembled schedule as a `Local72.Witness`. A numeric packet exists
for every list of stages, so the packet format adds no condition. -/

@[expose] public section
namespace EH26.Frame.Witness75
open Std Trajectory Cert50 Cert64 Run70 Describe60 Wire72 Records75 Tag75
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Local72 (Good)
set_option maxHeartbeats 4000000

section packet
variable {a : Nat}

def passOf (v : Input (a+1)) (ans : Answer) : Wire70.Pass a :=
  ((((v.step.alphabet,v.step.oldCommon),(v.step.oldLocal,v.step.arities),ans),
    (v.oldCommon,v.oldLocal),(v.common,v.column)),(v.optionCol,v.optionQ),v.observations)

def rawOf (v : Stage (a+1)) : Raw a :=
  (passOf v.row v.ans,v.aux.map fun w => (w.back,w.width,passOf w.row w.ans))

theorem stage_raw (v : Stage (a+1)) : stage (rawOf v) = tag v := by
  obtain ⟨row,ans,aux⟩ := v
  cases aux <;> rfl

def pack (k d N : Nat) (l : R.Enum.Block (k+1) (d+1)) (vs : List (Stage (a+1))) : Packet :=
  (⟨k,d,l,N⟩,⟨a,vs.map rawOf⟩)

theorem inputs_pack (k d N : Nat) (l : R.Enum.Block (k+1) (d+1)) (vs : List (Stage (a+1))) :
    inputs (pack k d N l vs) = vs.map tag := by
  simp only [inputs,pack,List.map_map]
  exact List.map_congr_left fun v _ => stage_raw v
end packet

end EH26.Frame.Witness75
