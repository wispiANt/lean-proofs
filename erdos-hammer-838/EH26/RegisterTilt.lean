module

public import EH26.RegisterStop

/-! Bayes' rule on the empirical path list. A revelation
itself can be encoded by keeping the old observation constant. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core EH25.Geo
variable {X H J K : Type} [DecidableEq H] [DecidableEq J] [DecidableEq K]

def posterior (xs : List X) (h : X → H) (x : X) (f : X → Rat) :=
  total xs (fun y => if h y = h x then f y else 0) / freq xs h (h x)

end EH26.Registers
