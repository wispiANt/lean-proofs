module

public import EH26.AltLoad
public import EH26.AltTurn

/-!
For a given direction, count chains by last edge. Prefixes in signed
slope order contain all chains appendable to a subsequent edge.
-/

@[expose] public section
namespace EH26.Alt
open Erdos838.Core Erdos838.Geometry EH25.Geo.Cutting

abbrev Chains := List (List Point)

structure Complete (xs : List Point) (d : Dir) (cs : Chains) : Prop where
  nd : cs.Nodup
  mem : ∀ c, c ∈ cs ↔ c.Sublist xs ∧ c ≠ [] ∧ Homogeneous c d

end EH26.Alt
