module

public import EH25.SweepLevel

/-! Multi-sweep finite trajectory with changing alphabets and directions.
The next simulator is universally quantified after the preceding complete
play, so its data may use that play. -/

@[expose] public section
namespace EH25.SweepOnline

namespace Program
variable {A Y : Type}

def filler {l : Level A} (s : l.State) : l.Out Y :=
  (⟨(s,[]),fun _ _ => l.padding⟩,l.dummy)

def initial (n : Nat) := (List.range n).map fun i => [i]

end Program
end EH25.SweepOnline
