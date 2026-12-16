module

public import Std

@[expose] public section

/-! Arithmetic replay of the finite certificates. Every successful
step is rechecked, including both inequalities bracketing each square root.
This file addresses the integer tests only. -/
namespace FranklWang.Replay

def S : Nat := 17592186044416

structure Box where
  l : Nat
  h : Nat
  ok : Bool := true
deriving Repr

def dot (a : Nat) : Box := ⟨a,a,true⟩
def frac (a b : Nat) : Box := ⟨a*S/b,(a*S+b-1)/b,0 < b⟩
def one := dot S
def two := dot (2*S)
instance : Add Box := ⟨fun a b => ⟨a.l+b.l,a.h+b.h,a.ok && b.ok⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.l-b.h,a.h-b.l,a.ok && b.ok && b.h ≤ a.l⟩⟩
instance : Mul Box := ⟨fun a b =>
  ⟨a.l*b.l/S,(a.h*b.h+S-1)/S,a.ok && b.ok⟩⟩
instance : Div Box := ⟨fun a b =>
  ⟨a.l*S/b.h,(a.h*S+b.l-1)/b.l,a.ok && b.ok && 0 < b.l⟩⟩
def sq (a : Box) := a*a
def lt (a b : Box) := a.ok && b.ok && a.h < b.l

def newton (x : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let z := (v+x/v)/2
    if v ≤ z then v else newton x k z

def root (x : Nat) : Box :=
  let a := x*S
  let v := newton a 56 (if a = 0 then 0 else if x ≤ S then S else 256*S)
  ⟨v,v+1,v*v ≤ a && a < (v+1)*(v+1)⟩

def radical (x : Box) : Box :=
  let a := root x.l
  let b := root x.h
  ⟨a.l,b.h,x.ok && a.ok && b.ok⟩

def f2 (x : Nat) := x*(x-1)
def f3 (x : Nat) := f2 x*(x-2)
def f4 (x : Nat) := f3 x*(x-3)

def leaf (m t orig goal : Nat) (H : Box) (point : Bool) (start stop : Nat) : Bool :=
  let scale := dot (m*S)
  let invP := frac m t
  let u := frac (t+1) m
  let swap := frac (m*(t+1)) t
  let sig := frac (f3 (m-1)) (m*m*m)
  let w := frac (t*t-1) t
  let e1 := frac (f2 (m-t-1)) (t*t)
  let e2 := frac ((t-1)*(3*m-t-4)) (t*(m-t))
  let ik := frac ((m-2)*(m-3)*(m-t-1)) (m*m*t*(t-1))
  let x := dot start
  let y := dot stop
  let L := dot (goal-start)
  let square := sq (one-L*u/dot goal)
  let rad := one-ik/square
  let r := root rad.l
  let rho := dot r.l
  let V := L*swap*y/(y+L*(one-u))
  let Z := H+invP*dot (stop-orig)+V/scale
  let wanted := x*(x*e1+(one-x)*e2)+sig*(sq V/scale)
  let base := w*(y*L)/(y+L)
  let linear := two*V*Z/(one+rho)
  let mass := dot V.h/rho
  let height := Z.h
  let cap := dot (mass.h/height*S)*sq (dot height)+sq (dot (mass.h%height))
  lt ik square && rad.ok && r.ok &&
    (!point || (S/16 ≤ r.l && goal < 2*start &&
      lt (two*sig*V*invP*(one/rho+u)) (w*(frac (2*start) goal-one)))) &&
    (lt (base+sig*linear) wanted ||
      (S/16 ≤ r.l && mass.ok && Z.ok && 0 < height && lt (base+sig*cap) wanted))

def split (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, a, b => test a b
  | k+1, a, b => test a b ||
    (let c := (a+b)/2
     a < c && split test k a c && split test k c b)

def advance (m t x y : Nat) (H : Box) (point : Bool) : Bool :=
  x == y || (x < y && if point then leaf m t x y H true x x
    else split (leaf m t x y H false) 10 x y)

def rate (n s t low : Nat) : Box :=
  let mu := frac (f2 (n-s)) (f2 s)
  let tau := frac (f2 (n-t)) (f2 t)
  let a := frac (f3 s) (f3 (n-s))
  let b := frac (f4 s) (f4 (n-s))
  let A := a*frac (f3 (n-t)) (f3 t)/(one+a*mu)
  let B := b*frac (f4 (n-t)) (f4 t)/(one-b*mu)
  let e := Box.mk (max A.l B.l) (max A.h B.h) (A.ok && B.ok) * sq (frac (n-4) (n-t-2))
  let factor := frac (n-2) (s-1)*frac (t*(n-s)) (s*(n-t))
  let den := frac (2*(n-t)) n*(frac (n-2) (t-1)-radical (factor*e))
  (tau+one-radical (sq (tau-one)+(mu-one+frac S low)*e))/den

def growth (n s t low high : Nat) (L : Box) : Box :=
  (frac t (n*(n-1))*rate n s t low +
   frac (n-t-1) (n*(n-1))*rate n s (t+1) low)/(one-L/dot high)

structure Bin where
  low : Nat
  high : Nat
  b : Nat
deriving Repr

def killed (n t old target : Nat) : Bool :=
  if t < n/2 then target*n > S*(t+1) else target+old > S

def bump (x m p : Nat) := x+p*(1073741824/m)

def stepBins (n t d dn : Nat) (L : Box) :
    List Bin → List Nat → Option (List Bin × List Nat)
  | [], ps => some ([], ps)
  | j::js, ps => do
    let b := j.b
    guard (d ≤ b && b ≤ S)
    let extra := if 50 ≤ n && 3*n ≤ 8*t && t < n/2 && j.high < S then
      growth n (n/4) t j.low j.high L else dot 0
    guard extra.ok
    let target := max (b+extra.l) dn
    if killed n t b target then stepBins n t d dn L js ps
    else
      let p::qs := ps | none
      let y := bump b n p
      guard (advance n t b y (dot (b-d)*frac n t) (50 ≤ n))
      let (next, rest) ← stepBins n t d dn L js qs
      let z := max target y
      if killed n t b z then some (next,rest)
      else some ({j with b := z}::next,rest)

def run (n : Nat) (L : Box) : Nat → Nat → Nat → List Bin → List Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, t, d, js, ps =>
    let D := frac (f3 t*(4*n-3*t-7)) (f4 (n-1))
    let T := frac (f2 (t-1)*(3*n-2*t-6)) (f3 (n-2))
    2*t < n && lt D (dot d) &&
      (if lt T (dot d) then ps.isEmpty else
       match ps with
       | [] => false
       | p::qs =>
         let dn := bump d (n-1) p
         T.ok && d ≤ T.l &&
          advance (n-1) t d dn ((T-dot d)*frac (n-1) (n-1-t)) (50 ≤ n) &&
          match stepBins n t d dn L js qs with
          | none => false
          | some ([], rest) => rest.isEmpty
          | some (next, rest) => run n L fuel (t+1) dn next rest)

def check (n : Nat) (ps : List Nat) : Bool :=
  let s := n/4
  let L := frac (f2 s) (f2 (n-1))
  let a := (frac 73 1000).h
  let b := (frac 80 1000).h
  let c := (frac 86 1000).h
  let bins := if n < 50 then [Bin.mk L.l S L.l] else
    [⟨L.l,a,L.l⟩,⟨a,b,a⟩,⟨b,c,b⟩,⟨c,S,c⟩]
  16 ≤ n && n < 200 && L.ok && L.h < a && run n L n s L.l bins ps

end FranklWang.Replay
