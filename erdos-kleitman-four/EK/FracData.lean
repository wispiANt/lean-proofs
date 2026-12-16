module

public import EK.Pack4Test

@[expose] public section


namespace EK.Large
open EK.Finite.Box

inductive Factor where
  | K | N | P | Q | E | I | T | U
  deriving DecidableEq

def Factor.poly : Factor → Packed
  | .K => sc 64 (bit 0) + bit 125
  | .N => sc 257 (bit 0) + sc 4 (bit 125)
  | .P => sc 255 (bit 0) + sc 4 (bit 125)
  | .Q => sc 254 (bit 0) + sc 4 (bit 125)
  | .E => sc 193 (bit 0) + sc 3 (bit 125)
  | .I => sc 65 (bit 0) + bit 125
  | .T => sc 191 (bit 0) + sc 3 (bit 125)
  | .U => sc 32766 (bit 0) + sc 1024 (bit 125) + sc 8 (bit 250)

def Factor.deg : Factor → Nat
  | .U => 2
  | _ => 1

structure Frac where
  num : Packed
  den : List Factor
  deg : Nat

namespace Frac
def lit (i : Nat) : Frac := ⟨bit i, [], 0⟩
def R : Frac := ⟨bit 125, [], 1⟩
def times (p q : Frac) : Frac := ⟨p.num*q.num, p.den ++ q.den, p.deg+q.deg⟩
def scale (p : Frac) (c : Rat) : Frac := ⟨sc c p.num, p.den, p.deg⟩
def divF (p : Frac) (f : Factor) : Frac := ⟨p.num, f :: p.den, p.deg⟩

def extend (p : Frac) : List Factor → Frac
  | [] => p
  | f::fs => let a := extend p fs
             ⟨a.num*f.poly, f::a.den, a.deg+f.deg⟩

def diff (l : List Factor) : List Factor → List Factor
  | [] => l
  | a::t => diff (l.erase a) t

def plus (p q : Frac) : Frac :=
  let a := extend p (diff q.den p.den)
  let b := extend q (diff p.den q.den)
  ⟨a.num+b.num, a.den, max a.deg b.deg⟩

instance : Add Frac := ⟨plus⟩
instance : Mul Frac := ⟨times⟩

def passes (p : Frac) : Bool := Pack4.passes p.deg p.num
end Frac
end EK.Large
