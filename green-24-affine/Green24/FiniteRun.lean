module

public import Green24.Screen

@[expose] public section

namespace Green24.Run

/-- The two affine charges, shifted by c*d in the paired case to keep
all arithmetic nonnegative. -/
def coeff (p : Bool) (a y : Nat) := if p then 5*a+2*y else 8*a
def bill (p : Bool) (c d : Nat) :=
  let m := c+d
  if p then 4*(m*m+1)+c*d else 8*(m*m+1)
def base (p : Bool) (c d u : Nat) :=
  let t := K c+K d+d*d/2
  8*H (c+d-u) + if p then 4*t else 8*(t+H (c+d))
def critical (p : Bool) (m u : Nat) :=
  let k := m-u
  let n := (m*m+2-k*k)/3
  if p then n else max n (m*m+1-(K m+H m+H k))

def alpha (p : Bool) := if p then 5 else 8
def beta (p : Bool) := if p then 3 else 8
def total (p : Bool) (c d u : Nat) :=
  base p c d u + 8*allowance c u + d*(alpha p*c+(8-alpha p)*u)
def spare (p : Bool) (c d u : Nat) := total p c d u - bill p c d
def loss (p : Bool) (x u : Nat) := alpha p*(x-u)+(8-alpha p)*(u-x)
def room (p : Bool) (c d u x : Nat) := spare p c d u - d*loss p x u
def Z (d u x : Nat) := max (2*d) (max x u)

def tune (p : Bool) (u : Nat) := ((if p then 47 else 97)*u+51)/103

/-- A common slope for the three minority row counts. -/
def support (x a u s r : Nat) :=
  let t := smaller (depth x u a) (r/s)
  s*(t*a+(x-t)*(u-t)) -
    (if t < smaller x u then (r-s*t)*(x+u-(2*t+1+a)) else 0)

def price (p : Bool) (c d x y u code : Nat) :=
  let a := c-x-y
  let tag := code%8
  let r := code/8
  let outside := tag==3
  let basic := tag==1
  let s := if basic then 1 else if tag==4 then 16 else if tag==5 then 24 else if tag==6 then 48 else 8
  let q := if basic then 0 else coeff p a y
  let t := if basic then 0 else coeff p x a
  let w := if basic then 0 else coeff p y x
  let left := q + r*(d-1) + support x (if outside then 1 else a+1) u s (r-q)
    + support y (if outside then 0 else x) u s (r-t)
    + support a (if outside then 0 else y) u s (r-w)
  let need := critical p (c+d) u
  decide (q ≤ r ∧ t ≤ r ∧ w ≤ r) &&
    (if basic then decide (left < need) else
      decide (left+base p c d u+(if outside then 8*allowance c u else 0)
        < bill p c d+(s-8)*need))

def weights : List Nat := [8,12,4,6,2,3,10,1,5,7,9,11,13,14,15]

def exception (p : Bool) (c d x y u b f : Nat) :=
  (c==9 && d==6 && x==3 && y==3 && u==3 && b==2 && f==2) ||
  (p && c==15 && d==2 &&
    ((x==4 && y==4 && u==2 && b==2) || (x==5 && y==5 && u==5 && b==1)))

def exactTest (p : Bool) (c d x y u b f : Nat) :=
  let a := c-x-y
  let g := d-b-f
  let X := kernel x (a+b) u+kernel y (x+f) u+kernel a (y+g) u
  let O := kernel x b u+kernel y f u+kernel a g u
  let P := base p c d u+coeff p a y*b+coeff p x a*f+coeff p y x*g
  let B := bill p c d
  let V := allowance c u
  decide (X < critical p (c+d) u) || decide (P+8*X < B) ||
    decide (P+8*(O+V) < B) || exception p c d x y u b f ||
    weights.any fun n =>
      let W := integerPrice x a b u n + integerPrice y x f u n + integerPrice a y g u n
      decide (P+8*((W+(32-n)*V)/32) < B)

def cellTest (p : Bool) (c d u x y code : Nat) :=
  let a := c-x-y
  let g := room p c d u x - d*beta p*y
  let q := (x+u)*(x+u)+8*(kernel x y u+kernel a y u)
  if 2*d*(8*allowance c u) ≤ Z d u x*g+2*d*q then
    if code=0 then
      every (d-1) fun k => every (d-(k+1)) (exactTest p c d x y u (k+1))
    else price p c d x y u code
  else true

def firstY (p : Bool) (c d u x : Nat) :=
  let w := (c+d+u)/3
  let t := smaller x (tune p u)
  let h := 16*(t+u)-Z d u x*beta p
  let L := 16*allowance c u - (2*((x+u)*(x+u))+16*((x-t)*(u-t))+Z d u x*room p c d u x/d)
  max (max (c-(2*x+w)) ((c+1-(x+w))/2)) (max (x-w) ((L+h-1)/h))

def lastY (p : Bool) (c d u x : Nat) :=
  let w := (c+d+u)/3
  let t := smaller x (tune p u)
  let h := Z d u x*beta p-16*(t+u)
  let L := 2*((x+u)*(x+u))+16*((x-t)*(u-t))+Z d u x*room p c d u x/d
  min (min (room p c d u x/(d*beta p)) (c-x))
    (min (min (c+w-2*x) ((c+w-x)/2)) (min (x+w) (if h=0 then c else (L-16*allowance c u)/h)))

def lineTest (p : Bool) (c d u x tape : Nat) :=
  let l := firstY p c d u x
  let h := lastY p c d u x
  if l ≤ h then every (h-l) fun i =>
    cellTest p c d u x (l+i) ((tape >>> (16*i))%65536)
  else true

def high (p : Bool) (c d u : Nat) :=
  let w := (c+d+u)/3
  let k := alpha p
  let l := beta p
  let F := spare p c d u
  min (min (u+F/(k*d)) ((c+2*w)/3)) ((2*(F/d+k*u)-l*(c-w))/(2*k-l))

def span (p : Bool) (c d u : Nat) := max (16*(tune p u+u)) (beta p*Z d u (high p c d u))
def credit (p : Bool) (c d u : Nat) :=
  let v := u-tune p u
  beta p*(8*(u*u)+16*(v*v))+span p c d u*spare p c d u/d
def debit (p : Bool) (c _d u : Nat) := beta p*16*allowance c u
def upperRate (p : Bool) (c d u : Nat) :=
  span p c d u*alpha p-beta p*(2*(high p c d u+3*u)+16*(u-tune p u))
def lowerRate (p : Bool) (c d u : Nat) :=
  span p c d u*(8-alpha p)+6*u*beta p

def firstX (p : Bool) (c d u : Nat) :=
  let w := (c+d+u)/3
  let F := spare p c d u
  max ((c+2-2*w)/3) (max (if p then u-F/(3*d) else 0)
    (u-(credit p c d u-debit p c d u)/lowerRate p c d u))

def lastX (p : Bool) (c d u : Nat) :=
  let k := upperRate p c d u
  if k=0 then high p c d u else
    min (high p c d u) (u+(credit p c d u-debit p c d u)/k)

def widthTest (p : Bool) (c d u : Nat) (tape : List Nat) :=
  let l := firstX p c d u
  let h := lastX p c d u
  if bill p c d ≤ total p c d u ∧
      (upperRate p c d u = 0 ∨ debit p c d u ≤ credit p c d u) ∧ l ≤ h then
    every (h-l) fun i => lineTest p c d u (l+i) (tape[i]?.getD 0)
  else true

def scan (p : Bool) (c d : Nat) (tape : List (List Nat)) :=
  let l := max 1 (2*d-c)
  let h := min (c-(d+1)/2) (c+(if d ≤ 3 then 1 else 0)-d)
  every (h-l) fun i => widthTest p c d (l+i) (tape[i]?.getD [])

end Green24.Run
