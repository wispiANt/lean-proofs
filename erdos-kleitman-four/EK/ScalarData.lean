module

public import EK.FracData
public import EK.LargeRows

@[expose] public section


namespace EK.Large

inductive Scalar where
  | c (v : Rat)
  | rank
  | plus (p q : Scalar)
  | times (p q : Scalar)
  | scale (p : Scalar) (s : Rat)
  | divF (p : Scalar) (a : Factor)

namespace Scalar
instance : Add Scalar := ⟨plus⟩
instance : Mul Scalar := ⟨times⟩
instance : Neg Scalar := ⟨fun p => p.scale (-1)⟩
instance : Sub Scalar := ⟨fun p q => p + -q⟩
instance (n : Nat) : OfNat Scalar n := ⟨c n⟩

def pack : Scalar → Frac
  | c a => (Frac.lit 0).scale a
  | rank => (Frac.lit 0).scale 64 + Frac.R
  | plus p q => pack p + pack q
  | times p q => pack p * pack q
  | scale p a => (pack p).scale a
  | divF p a => (pack p).divF a

def val (k : Rat) : Scalar → Rat
  | c a => a
  | rank => k
  | plus p q => val k p + val k q
  | times p q => val k p * val k q
  | scale p a => a * val k p
  | divF p a => val k p / match a with
    | .K => k
    | .N => 4*k+1
    | .P => 4*k-1
    | .Q => 4*k-2
    | .E => 3*k+1
    | .I => k+1
    | .T => 3*k-1
    | .U => 8*k^2-2

end Scalar
end EK.Large
