module

public import RainbowP5.Replay

@[expose] public section

namespace RainbowP5
abbrev Color := Fin 4
abbrev Raw := Fin 128
abbrev Label := Fin 64

-- Give finite numerals the same proof arguments in every module.
-- Otherwise Lean caches auxiliary proofs under module-dependent names.
theorem fourNonzero : NeZero 4 := inferInstance
theorem labelsNonzero : NeZero 64 := inferInstance
attribute [local instance] fourNonzero labelsNonzero

def relabel (c : Color) : Nat :=
  if c = 0 then swap0 else if c = 1 then swap1 else if c = 2 then swap2 else swap3

def permits (c : Color) (i j : Label) : Bool :=
  bit adj (64 * image (relabel c) i + image (relabel c) j) == 1

def hasColor (x : Raw) (c : Color) : Bool := bit x c == 1

def family (s : Nat) (c d : Color) : Bool :=
  if s < 4 then s == c.val || s == d.val else s != c.val + 4 && s != d.val + 4

def side (x y : Raw) (c : Color) : Bool :=
  hasColor x c && decide (∀ d : Color, c ≠ d → hasColor y d → family (x.val / 16) c d)

-- Composite of all domination moves, including an arbitrary image for empty palettes.
def projection : Nat := 0xff7c2695b5d654e286141000fb6be791e69650b1c6101000f75ba98dc6564cc246081000f34b6889d61648d2060c1000ef3b2785c616ecd246101000eb2ae6e9d65644c206141000e71e6881b69640b2860c1000e38aa97de5d63ce1c6081000

def compress (x : Raw) : Label :=
  ⟨image projection x, Nat.lt_succ_of_le Nat.and_le_right⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

end RainbowP5
