module

public import EH26.Half86.GraphBound
public import EH26.Half86.GraphLogs

/-! The certificate: a list of records, each checked against its children. -/

@[expose] public section
namespace Half.Graph

/-- A program of words of length `len` with `ones` ones. `opts` is a flat list
of quadruples (weight q, left child, right child, v = ⌈prec·log₂(D/q)⌉ with D the sum
of the weights) for a decision of stage `stage` at time `time`. An empty list means a constant word. Claims: size ≤ 2^bits,
F·W_{j+1} ≤ up[j] and lo ≤ F·S, where F = prec·gain. -/
structure Rec where
  len : Nat
  ones : Nat
  stage : Nat
  bits : Nat
  time : Nat
  lo : Nat
  up : List Nat
  opts : List Nat

/-- Record i is at the root for i = 0, the children of i are 2i+1 and 2i+2. -/
inductive Tab where
  | nil
  | node (r : Rec) (a b : Tab)

def Tab.get : Tab → Nat → Rec
  | nil, _ => ⟨0,0,0,0,0,0,[],[]⟩
  | node r a b, i => bif Nat.beq i 0 then r else
      bif Nat.beq (i%2) 1 then a.get (i/2) else b.get (i/2-1)

structure Ent where
  q : Nat
  l : Nat
  r : Nat
  v : Nat

def parse : List Nat → List Ent
  | q :: l :: r :: v :: os => ⟨q,l,r,v⟩ :: parse os
  | _ => []

def sum (f : Ent → Nat) : List Ent → Nat
  | [] => 0
  | o :: os => f o + sum f os

/-- Shapes, gaps, stages and sizes. -/
def scan (t : Tab) (i s d e a b : Nat) : Nat → List Ent → Bool
  | _, [] => true
  | lo, o :: os =>
    Nat.blt 0 o.q && Nat.blt o.l i && Nat.blt o.r i &&
    Nat.beq (t.get o.l).len d && Nat.beq (t.get o.r).len e && Nat.ble lo (t.get o.l).ones &&
    Nat.beq ((t.get o.l).ones + (t.get o.r).ones) a &&
    Nat.ble (t.get o.l).stage s && Nat.ble (t.get o.r).stage s &&
    Nat.ble ((t.get o.l).bits + (t.get o.r).bits) b && scan t i s d e a b ((t.get o.l).ones + s) os

def axpy (q : Nat) : List Nat → List Nat → List Nat → List Nat
  | a :: l, b :: r, c :: acc => (q*(a+b)+c) :: axpy q l r acc
  | _, _, _ => []

def rows (t : Tab) : List Ent → List Nat → List Nat
  | [], acc => acc
  | o :: os, acc => rows t os (axpy o.q (t.get o.l).up (t.get o.r).up acc)

/-- The brackets of the branch probabilities. -/
def logs (p D : Nat) : List Ent → Bool
  | [] => true
  | o :: os => Nat.ble (D^p) (o.q^p*2^o.v) && Nat.ble (o.q^p*2^o.v) (2*D^p) && logs p D os

/-- D·v covers the sum and, from stage s on, the branch entropy H. -/
def covers (D H s : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | j, v :: vs, c :: cs => Nat.ble (c + bif Nat.ble s j then H else 0) (D*v) && covers D H s (j+1) vs cs

def okRec (p G : Nat) (t : Tab) (i : Nat) : Bool :=
  match parse (t.get i).opts with
  | [] => (Nat.beq (t.get i).ones 0 || Nat.beq (t.get i).ones (t.get i).len) && Nat.beq (t.get i).lo 0
  | o :: os =>
    Nat.ble 1 (t.get i).stage && Nat.ble (t.get i).time (t.get i).len &&
    Nat.ble (o::os).length (t.get i).bits &&
    scan t i (t.get i).stage (t.get i).time ((t.get i).len - (t.get i).time) (t.get i).ones
      ((t.get i).bits - (o::os).length) 0 (o::os) &&
    logs p (sum (·.q) (o::os)) (o::os) &&
    covers (sum (·.q) (o::os)) (sum (fun o' => G*(o'.q*o'.v)) (o::os))
      (t.get i).stage 1 (t.get i).up (rows t (o::os) ((t.get i).up.map fun _ => 0)) &&
    Nat.ble ((sum (·.q) (o::os))*(t.get i).lo)
      (sum (fun o' => o'.q*((t.get o'.l).lo + (t.get o'.r).lo + G*(o'.v-1))) (o::os))

/-- Records m, …, m+c−1. -/
def okFrom (p G : Nat) (t : Tab) (m : Nat) : Nat → Bool
  | 0 => true
  | c+1 => okRec p G t (m+c) && okFrom p G t m c

/-- The k−1 bounds of the top record are below R·j. -/
def under (R : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, v :: vs => Nat.blt v (R*j) && under R (j+1) vs

structure Cert where
  k : Nat
  prec : Nat
  gain : Nat
  n : Nat
  tab : Tab
  rho : Nat
  yn : Nat
  yd : Nat

/-- The top record is n−1. The price is yn/yd. -/
def Cert.fin (c : Cert) : Bool :=
  let r := c.tab.get (c.n-1)
  Nat.ble 8 c.k && Nat.blt 0 c.n && Nat.blt 0 c.prec && Nat.blt 0 c.gain && Nat.blt 0 c.yn && Nat.blt 0 c.yd &&
  Nat.blt r.stage c.k && Nat.ble r.bits (10+2*(max 256 (4*c.k))^3) &&
  Nat.beq r.up.length (c.k-1) && under c.rho 1 r.up && Nat.blt 1 r.lo &&
  Nat.blt (c.rho*r.len*(c.prec*c.gain)*c.yd) (c.yn*(r.lo-1)^2)

def Cert.part (c : Cert) (m l : Nat) : Bool := okFrom c.prec c.gain c.tab m l

end Half.Graph
