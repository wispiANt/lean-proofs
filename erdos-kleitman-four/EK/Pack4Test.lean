module

public import EK.Box

@[expose] public section


namespace EK.Large.Pack4
open EK.Finite.Box

def rep (d : Nat) : Nat := ((1 <<< (1024*(125*(d+1))))-1)/(2^1024-1)

def passes (d : Nat) (p : Packed) : Bool :=
  decide (0 < p.den ∧ p.mass < 2^1022 ∧ (rep d : Int) ≤ p.val ∧
    ((p.val.toNat - rep d) &&& (rep d * 2^1023)) = 0)

end EK.Large.Pack4
