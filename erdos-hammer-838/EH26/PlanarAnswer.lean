module

public import EH26.Convention
public import EH26.GeoHalf
public import EH26.GeoPositive
public import EH26.ProductMarked
public import EH26.SpeedCompact
public import EH26.SpliceBridge

/-! Specialize the approximation algorithm to the chronological triangle game.
The two remaining inputs must concern exactly the same predicate. -/

@[expose] public section
namespace EH26.Original
open Erdos838 EH25.Opt EH26.Geo EH26.Tail
open EH26.Geo.Words.Game

theorem comparison {ε : Rat} (p : 0 < ε) :
    Eventually (fun n => normalized f n ≤ Geo.scale n ∧ Geo.scale n < normalized f n + ε) :=
  Splice.gap Splice.local_proved p

end EH26.Original
