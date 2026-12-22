module

public import EH26.Assembly75
public import EH26.Pad74

/-! One shared interface for all stages. Every record type of the schedule
embeds in the final records by canonical blank extension. A stage reads and
writes its interfaces at the embedded words. Adjacent stages then evaluate
the same interface at the same word, so their seeds agree exactly. -/

@[expose] public section
namespace EH26.Frame.Records75
open Std Trajectory Cert50 Cert64 Run70 Test69 Describe60 Wire72
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Local72 (Good)
set_option maxHeartbeats 4000000
set_option quotPrecheck false
variable {F A B : Type}

/-- Records `Y` inside the final records `F`. -/
structure Embeds (F Y : Type) where
  up : Y → F
  down : F → Y
  legal : ∀ y, down (up y) = y

namespace Embeds
def full : Embeds F F := ⟨id,id,fun _ => rfl⟩

/-- Undo one public answer. `up` inserts the canonical blank reply. -/
def before (e : Embeds F B) (z : Round A B) : Embeds F A where
  up := e.up ∘ z.extend
  down := z.prior ∘ e.down
  legal y := by simp [e.legal,z.legal]

end Embeds

end EH26.Frame.Records75
