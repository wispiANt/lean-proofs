module

public import EH26.SweepReach
public import EH26.SweepVisit

/-! Compile regular terminal tests backwards through all visits. The
observed state X may be a quotient of the actual local state. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepOrder EH25.SweepCodes
variable {A D U Z B C S W V X Y : Type}

def orient (f : Bool) (xs : List X) := if f then xs else xs.reverse

/-- Retain the reading direction to avoid introducing two powersets
when consecutive traversals are in opposite directions. -/
structure Reader (X : Type) where
  machine : DFA X
  forward : Bool

namespace Reader
variable (d : Reader X)

def check (xs : List X) := d.machine.accepts (orient d.forward xs)

end Reader

end EH26.Sweep
