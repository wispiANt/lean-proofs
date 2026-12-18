module

public import Std

@[expose] public section

/-! Exact natural-number tests for the closed rectangles of the induction.
All endpoints are scaled by S. Saturating subtraction implements a floor at zero
for the incidence bounds and tangent remainder. -/
namespace FW.Cells

def S : Nat := 281474976710656
def p : Nat := 180253254582120
def q := S - p - 1
def m := p*p/S
def up (x y : Nat) := (x+y-1)/y
def mh := up ((p+1)^2) S

structure Exp where
  a : Nat
  b : Nat

def power (k : Nat) (e : Exp) (t : Nat) : Bool :=
  let z := k^e.a * S^e.b
  t^e.b * S^e.a ≤ z && z < (t+1)^e.b * S^e.a

def fact : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fact i

def w (n i : Nat) :=
  up (fact n / (fact i * fact (n-i)) * (S-p)^i * (p+1)^(n-i)) (S^(n-1))

def pair (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => pair n j + max (w n j) (w n (n-1-j))

def cost (n k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cost n k i + w n i * (k-i)

def bound (n M k c : Nat) := (k*M-c)*S/(M*n)
def extra := 330*p^7*q^4/(11*S^10)

def rank (n M k : Nat) :=
  let r := bound n M k (cost n k k)
  if n = 11 then
    max r (min (bound n M 3 (cost n 3 3 - extra)) (bound n M 5 (cost n 5 4)))
  else r

structure Row where
  v : Nat
  V : Nat
  xl : Nat
  xh : Nat
  A : Nat
  T : Nat
  t : Nat
  f : Nat
  i : Nat
  R : Nat
  H : Nat
  U : Nat
  k : Nat

def row (n : Nat) (B b : Exp) (l h : Nat) (r : Row) : Bool :=
  let inv : Exp := ⟨b.b,b.a⟩
  let ml := m*r.v/S
  let mu := up (mh*(r.V+1)) S
  let hit := if n = 28 then 0 else q*p^(n-1)/S^(n-1)
  let a := max (rank n ml r.k) (hit*S/mu)
  let u := max l (min h S)
  power l inv r.v && power h inv r.V &&
  power r.v B r.xl && 0 < r.xh && power (r.V+1) B (r.xh-1) &&
  0 < r.xl && 0 < ml && 0 < mu && r.k ≤ n && a ≤ q+1 &&
  0 < r.A && power (up ((S-a)*S) p) B (r.A-1) &&
  power (a*S/(q+1)) B r.T && r.T < r.A &&
  power u inv r.t && power r.t B r.f

def gain (B b : Exp) (l h : Nat) (r : Row) :=
  let u := max l (min h S)
  let num := B.a*b.b
  let den := B.b*b.a
  (r.f*den + S*num - (S*den + u*num))/den

def gap (r : Row) := up (r.xh*(r.A-r.T)) S

def grid (B : Exp) (D : Nat) (r : Row) : Bool :=
  let a := r.i*(S/32768)
  a < q && power ((S-a)*S/(p+1)) B r.R &&
  0 < r.H && power (up (a*S) q) B (r.H-1) && power (a*S/(q+1)) B r.U &&
  (r.i == 0 || r.H + min (r.A-r.T) (up (S*D) r.xl) ≤ r.R) &&
  S < r.R && r.U < S

def phi (r : Row) := S*(r.R-S)/(r.R-r.U)

inductive Tree where
  | x (left right : Tree)
  | z (left right : Tree)
  | empty
  | score (a b c : Row)

def visit (n : Nat) (B b : Exp) (x X z Z : Nat) : Tree → Bool
  | .x l r => visit n B b x ((x+X)/2) z Z l && visit n B b ((x+X)/2) X z Z r
  | .z l r => visit n B b x X z ((z+Z)/2) l && visit n B b x X ((z+Z)/2) Z r
  | .empty => 3*S < x+z || min X (3*S-x-z) < max z (3*S-X-Z)
  | .score a d c =>
    let y := max z (3*S-X-Z)
    let Y := min X (3*S-x-z)
    let G := gain B b x X a + gain B b y Y d + gain B b z Z c
    let D := min (gap a) (min (gap d) (gap c))
    y ≤ Y && row n B b x X a && row n B b y Y d && row n B b z Z c &&
    0 < D && grid B D a && grid B D d && grid B D c &&
    S < S*G/D + phi a + phi d + phi c

structure Start where
  s : Nat
  t : Nat
  lo : Nat
  v : Nat
  hi : Nat

def xmax (r : Start) := up (S*S) r.lo
def zmin (n : Nat) (r : Start) :=
  if n = 28 then 3*S-2*xmax r else S*r.v/(r.hi+1)

def check (n : Nat) (B b : Exp) (r : Start) (tree : Tree) : Bool :=
  let L := if n = 28 then 2*S else pair n n
  6 ≤ n && n ≤ 28 && 0 < b.a && b.a < b.b && B.a < B.b && b.a*B.b ≤ B.a*b.b &&
  (n != 11 || extra < cost n 3 3) &&
  power (w n 0) b r.s && power (up L 2) b r.t && power m b r.lo &&
  power (p^(n-1)/S^(n-2)) b r.v && power mh b r.hi &&
  r.s+1+2*(r.t+1) < 3*r.lo && 0 < zmin n r && zmin n r < S && S < xmax r &&
  visit n B b S (xmax r) (zmin n r) S tree

end FW.Cells
