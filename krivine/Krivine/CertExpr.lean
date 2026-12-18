module
public import Krivine.Decode
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Signed polynomial expressions for the finite inverse calculation.
The first variable is the inner one and is packed at stride 20.
-/
namespace Krivine.Cert
open Polynomial CAS.Numerics
noncomputable section

abbrev Poly := Polynomial (Polynomial ℤ)

inductive Expr
| lit (n : ℕ)
| u
| v
| plus (a b : Expr)
| times (a b : Expr)
| neg (a : Expr)

namespace Expr

def val {R : Type*} [CommRing R] (x y : R) : Expr → R
| lit n => n
| u => x
| v => y
| plus a b => val x y a + val x y b
| times a b => val x y a * val x y b
| neg a => -val x y a

def poly : Expr → Poly := val (C X) X

def deg : Expr → ℕ
| lit _ | v => 0
| u => 1
| plus a b => max a.deg b.deg
| times a b => a.deg + b.deg
| neg a => a.deg

def mass : Expr → ℕ
| lit n => n
| u | v => 1
| plus a b => a.mass + b.mass
| times a b => a.mass * b.mass
| neg a => a.mass

def envelope : Expr → Polynomial ℤ
| lit n => C n
| u => X
| v => X^20
| plus a b => a.envelope + b.envelope
| times a b => a.envelope * b.envelope
| neg a => a.envelope

def packed (e : Expr) (b : ℤ) := val b (b^20) e

def valid (e q : Expr) : Prop :=
  e.deg ≤ 19 ∧ q.deg ≤ 19 ∧ e.mass + q.mass < 2^224 ∧ e.packed (2^224) = q.packed (2^224)

end Expr
end
end Krivine.Cert
