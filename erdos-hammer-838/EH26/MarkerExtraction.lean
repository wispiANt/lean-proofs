module

public import EH26.MarkerDyadic
public import EH26.MarkerSeparated
public import EH26.MarkerTransfer

/-! The deterministic extraction for a fixed sample. The only bad
events to exclude here are contacts with frozen lines and changes
of an eligible predicate on the actual successor piece. The
probability estimates require separate hypotheses on the underlying
experiment. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open RealPlane EH25.Opt

variable {k : Nat} {H : Schedule k} {D P Ω : Type} {S : System D}

def Installed (R : Register P Ω S) (Y : Ω → Terminal S.groups) :=
  ∀ w, S.point (R.terminal w) = embed (Y w).point ∧ ∀ j < S.groups,
    S.band (R.terminal w) j = constantBand ((Y w).band j) ((Y w).gap j)

end EH26.Geo.Words.Game.Marker
