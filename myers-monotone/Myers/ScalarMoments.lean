module

public import Myers.Sampling

@[expose] public section

namespace Myers.Sampling
open Finset

structure Moments where
  k0 : ℤ
  P : ℤ
  PP : ℤ
  PPP : ℤ
  R : ℤ
  T : ℤ
  PR : ℤ
  PT : ℤ
  M : ℤ
  B : ℤ

def edge (b : Bool) : ℤ := if b then 1 else 0
def tri (b : Bool) (x y z : Bool) : ℤ :=
  if x = b ∧ y = b ∧ z = b then 1 else 0
def quad (b : Bool) (x y z u v w : Bool) : ℤ :=
  if x = b ∧ y = b ∧ z = b ∧ u = b ∧ v = b ∧ w = b then 1 else 0

def Moments.eval (c : Moments) (r : Fin 6 → Fin 6 → Bool) : ℤ :=
  let p := edge (r 0 1)
  let pp := p * edge (r 2 3)
  let t := fun b => tri b (r 0 1) (r 0 2) (r 1 2)
  let q := fun b => quad b (r 0 1) (r 0 2) (r 0 3) (r 1 2) (r 1 3) (r 2 3)
  c.k0 + c.P*p + c.PP*pp + c.PPP*(pp * edge (r 4 5)) +
    c.R*t true + c.T*t false + c.PR*(t true * edge (r 3 4)) +
    c.PT*(t false * edge (r 3 4)) + c.M*(q true + q false) + c.B*q false

def colour {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Bool :=
  decide (i < j) == decide (π i < π j)

end Myers.Sampling
